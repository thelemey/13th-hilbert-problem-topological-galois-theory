import Septic.RadicalDegree

/-! Записка 43, §6. В поле ожидаемой степени любую замену
радикалов с теми же квадратами можно продолжить до гомоморфизма.
На базисных произведениях умножение задаёт симметрическая разность. -/
namespace Septic
open Module Finset
open scoped symmDiff

variable {ι F M N : Type} [Field F] [Field M] [Field N] [Algebra F M] [Algebra F N]
    {a : ι → F} {x : ι → M} {y : ι → N}

theorem radical_mul [DecidableEq ι] (hx : ∀ i, x i ^ 2 = algebraMap F M (a i))
    (s t : Finset ι) :
    radicalProducts x s * radicalProducts x t =
      (∏ i ∈ s ∩ t, a i) • radicalProducts x (s ∆ t) := by
  have hd : Disjoint (s ∆ t) (s ∩ t) := by
    rw [disjoint_left]
    intro i hi hj
    rw [mem_symmDiff] at hi
    rw [mem_inter] at hj
    tauto
  have hu : (s ∆ t) ∪ (s ∩ t) = s ∪ t := by
    ext i
    simp only [mem_union,mem_symmDiff,mem_inter]
    tauto
  simp only [radicalProducts,Algebra.smul_def,map_prod,← hx,pow_two]
  rw [← prod_union_inter,← hu,prod_union hd,mul_assoc,prod_mul_distrib,mul_comm]

theorem radical_basis [Fintype ι] [CharZero F] [FiniteDimensional F M]
    (h : IndependentSquares a) (hx : ∀ i, x i ^ 2 = algebraMap F M (a i))
    (hn : finrank F M = 2 ^ Fintype.card ι) :
    ∃ B : Basis (Finset ι) F M, ∀ s, B s = radicalProducts x s := by
  classical
  have hl := radical_products_independent h hx
  have hs := hl.span_eq_top_of_card_eq_finrank (by rw [hn,Fintype.card_finset])
  exact ⟨Basis.mk hl hs.ge,fun s => Basis.mk_apply _ _ s⟩

theorem mul_on_basis [Fintype ι] {B : Basis ι F M} {f : M →ₗ[F] N}
    (h : ∀ i j, f (B i * B j) = f (B i)*f (B j)) :
    ∀ u v, f (u*v) = f u*f v := by
  classical
  have left (i : ι) (v : M) : f (B i*v) = f (B i)*f v := by
    rw [← B.sum_repr v,mul_sum,map_sum,map_sum,mul_sum]
    exact sum_congr rfl fun j _ => by rw [mul_smul_comm,map_smul,h,map_smul,mul_smul_comm]
  intro u v
  rw [← B.sum_repr u,sum_mul,map_sum,map_sum,sum_mul]
  exact sum_congr rfl fun i _ => by rw [smul_mul_assoc,map_smul,left,map_smul,smul_mul_assoc]

theorem radical_substitution [Fintype ι] [CharZero F] [FiniteDimensional F M]
    (h : IndependentSquares a) (hx : ∀ i, x i ^ 2 = algebraMap F M (a i))
    (hn : finrank F M = 2 ^ Fintype.card ι) (hy : ∀ i, y i ^ 2 = algebraMap F N (a i)) :
    ∃ f : M →ₐ[F] N, ∀ i, f (x i) = y i := by
  classical
  obtain ⟨B,hB⟩ := radical_basis h hx hn
  let f := B.constr F (radicalProducts y)
  have he (s : Finset ι) : f (radicalProducts x s) = radicalProducts y s := by
    rw [← hB]
    exact B.constr_basis F _ s
  have hf : f 1 = 1 := by simpa [radicalProducts] using he ∅
  have hm : ∀ u v, f (u*v) = f u*f v := by
    apply mul_on_basis (B := B)
    intro s t
    rw [hB,hB,radical_mul hx,map_smul,he,he,he,radical_mul hy]
  refine ⟨AlgHom.ofLinearMap f hf hm,fun i => ?_⟩
  change f (x i) = y i
  simpa [radicalProducts] using he {i}

end Septic
