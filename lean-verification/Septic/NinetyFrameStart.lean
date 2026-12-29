import Septic.NinetyFrame

/-! Записка 52. Очистка знаменателей над аффинной прямой и начальная система столбцов. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {m n e : ℤ} {π : M} {ι : Type} [Fintype ι]
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι M} {C : Matrix ι ι k} {r : ι → ℤ}
variable {V : Submodule k⟮s⟯ (ι → M)} {u : ι → M}
variable {B : Layers l s} {d : ι → ℤ} {j : ι}

omit [DecidableEq ι] in
theorem clear_matrix (A : Matrix ι ι M) (h : CurveField k M) (hs : Transcendental k s) :
    ∃ c : k⟮s⟯, c ≠ 0 ∧ ∀ (w : Place k M), w.val s ≤ 1 →
      ∀ i j, w.val ((c:M)*A i j) ≤ 1 := by
  letI := finite_parameter h.fg h.trdeg hs
  obtain ⟨_,_,hfrac,ht,he⟩ := parameter_fraction hs
  let T := univ.image (fun p : ι × ι => A p.1 p.2)
  obtain ⟨a,ha,hi⟩ := exists_integral_multiples k[X] k⟮s⟯ T
  refine ⟨algebraMap k[X] k⟮s⟯ a,fun hz => ha (IsFractionRing.injective k[X] k⟮s⟯
    (hz.trans (map_zero _).symm)),?_⟩
  intro w hw i j
  have hh := hi (A i j) (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
  rw [Algebra.smul_def,IsScalarTower.algebraMap_apply k[X] k⟮s⟯ M] at hh
  exact integral_place (A:=k[X]) (fun p => by rw [he]; exact w.property.integral_polynomial hw p) hh

omit [DecidableEq ι] in
theorem large_twist (B : Layers l s) (A : Matrix ι ι M) :
    ∃ n : ℤ, ∀ (w : Place k M), 1 < w.val s → ∀ j, BoundedAt w (5-7*n) (A.col j) := by
  let U := B.seven ×ˢ (univ : Finset (ι × ι))
  let f (p : Valuation M ℤᵐ⁰ × (ι × ι)) := (5-placeOrder p.1 (A p.2.1 p.2.2)).toNat
  refine ⟨(U.sup f : ℕ),?_⟩
  intro w hw j i
  have hv : w.val ∈ B.seven := (B.seven_mem _).mpr ⟨w.property,order_of_pole _ hw⟩
  have hh : (5-placeOrder w.val (A i j)).toNat ≤ U.sup f :=
    le_sup (f:=f) (show (w.val,i,j) ∈ U from mem_product.mpr ⟨hv,mem_univ _⟩)
  exact (AtLeast.exact_order w (A i j)).weaken (by omega)

theorem initial_frame (h : CurveField k M) (hs : Transcendental k s) (B : Layers l s)
    (ha : A.det ≠ 0) (hv : ∀ i, A.col i ∈ V) :
    ∃ (d : ι → ℤ) (U : Matrix ι ι M), Frame B V d U := by
  obtain ⟨c,hc,hi⟩ := clear_matrix A h hs
  let U : Matrix ι ι M := of fun i j => (c:M)*A i j
  obtain ⟨n,hn⟩ := large_twist B U
  refine ⟨fun _ => n,U,?_,?_,?_⟩
  · have hh : (c:M) ≠ 0 := fun he => hc (Subtype.ext he)
    unfold U
    rw [det_mul_row]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => hh) ha
  · exact fun i => V.smul_mem c (hv i)
  intro j
  refine ⟨fun w hw i => ?_,fun w hw => hn w hw j⟩
  exact (AtLeast.regular.mpr (hi w hw i j)).weaken (neg_nonpos.mpr (B.finite_coeff hw))

end Septic.Ninety
