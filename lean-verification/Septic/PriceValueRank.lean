import Septic.PriceValueInterpolation

/-! Записка 58. §4. Ранг модели не превышает число меток по интерполяции в разделяющем элементе. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1200000
variable {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G]
    {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → G} {u w : G → M}
open Polynomial Lagrange
variable [Fintype G]

omit [Group G] in
theorem interp_injective (hi : Function.Injective w) {a b : G → M}
    (h : ∀ i : Fin (Fintype.card G),
      (interpolate univ w a).coeff i = (interpolate univ w b).coeff i) : a = b := by
  have he : interpolate univ w a = interpolate univ w b := by
    ext j
    by_cases hj : j < Fintype.card G
    · exact h ⟨j,hj⟩
    have hz (v : G → M) : (interpolate univ w v).coeff j = 0 := by
      apply coeff_eq_zero_of_degree_lt
      have hh := degree_interpolate_lt (s:=univ) v hi.injOn
      rw [card_univ] at hh
      exact hh.trans_le (by exact_mod_cast le_of_not_gt hj)
    rw [hz,hz]
  funext i
  rw [← eval_interpolate_at_node (s:=univ) a hi.injOn (mem_univ i),he,
    eval_interpolate_at_node b hi.injOn (mem_univ i)]

omit [Group G] in
theorem interp_rank {D : Type} [Field D] [Algebra D M] (R : Subalgebra D (G → M))
    (hi : Function.Injective w)
    (hh : ∀ a : R, ∀ i : Fin (Fintype.card G),
      ∃ c : D, algebraMap D M c = (interpolate univ w a.val).coeff i) :
    FiniteDimensional D R ∧ finrank D R ≤ Fintype.card G := by
  let F := algebraMap D M
  choose c hc using hh
  let f : R →ₗ[D] (Fin (Fintype.card G) → D) :=
    { toFun := c
      map_add' := by
        intro a b
        funext i
        apply F.injective
        change F (c (a+b) i) = F (c a i + c b i)
        rw [show F = algebraMap D M from rfl,map_add,hc,hc,hc]
        change (interpolate univ w (a.val+b.val)).coeff i.val = _
        rw [map_add,coeff_add]
      map_smul' := by
        intro t a
        funext i
        apply F.injective
        change F (c (t • a) i) = F (t * c a i)
        rw [show F = algebraMap D M from rfl,map_mul,hc,hc]
        have hs : (t • a : R).val = F t • a.val := by
          funext g
          exact (Algebra.smul_def t (a.val g)).trans (smul_eq_mul (F t) (a.val g)).symm
        rw [hs,map_smul,coeff_smul,smul_eq_mul]
        rfl }
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply interp_injective hi
    intro i
    exact (hc a i).symm.trans ((congrArg F (congrFun h i)).trans (hc b i))
  refine ⟨FiniteDimensional.of_injective f hf,?_⟩
  letI := FiniteDimensional.of_injective f hf
  simpa only [finrank_pi,Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective hf

theorem value_rank [CharZero M] [IsAlgClosed M] (hw : w ∈ modelOver L π)
    (hi : Function.Injective w) :
    FiniteDimensional (L.comap E.val) (modelOver L π) ∧
    finrank (L.comap E.val) (modelOver L π) ≤ Fintype.card G := by
  apply interp_rank _ hi
  exact fun a i => interp_mem hw a.property hi i

end Septic.Price
