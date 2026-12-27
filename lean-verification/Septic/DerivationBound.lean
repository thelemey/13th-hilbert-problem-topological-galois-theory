import Septic.AffinePlaces
import Septic.CurveResidue
import Septic.DifferentialBasis

/-! Записки 45–46. Норма производной на локальном кольце
достигается на одной из конечного числа аффинных образующих. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {R : Subalgebra F M} {d : Derivation F M M} {π : M}

theorem val_mul_bound {a b : M} {c : ℤᵐ⁰} (ha : v a ≤ 1) (hb : v b ≤ c) :
    v (a*b) ≤ c := by
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_right ha (WithZero.zero_le _)).trans (by rwa [one_mul])

theorem affine_derivative_bound {B : Finset M} (hR : Algebra.adjoin F (B : Set M) = R)
    (hv : AffineAt R v) {m : ℤᵐ⁰} (hb : ∀ a ∈ B, v (d a) ≤ m)
    (hx : v x ≤ 1) : v (d x) ≤ m := by
  have he (a : M) (ha : a ∈ Algebra.adjoin F (B : Set M)) : v (d a) ≤ m := by
    refine Algebra.adjoin_induction (p := fun b _ => v (d b) ≤ m) ?_ ?_ ?_ ?_ ha
    · exact fun a h => hb a h
    · intro a
      rw [d.map_algebraMap,map_zero]
      exact WithZero.zero_le _
    · intro b c _ _ ib ic
      rw [map_add]
      exact v.map_add_le ib ic
    · intro b c hb' hc' ib ic
      rw [d.leibniz,smul_eq_mul,smul_eq_mul]
      exact v.map_add_le (val_mul_bound (hv.1 b (hR ▸ hb')) ic)
        (val_mul_bound (hv.1 c (hR ▸ hc')) ib)
  rw [hR] at he
  obtain ⟨b,hb',c,hc,hc',rfl⟩ := hv.2 x hx
  rw [d.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_pow,v.map_inv,hc',
    inv_one,one_pow,one_mul]
  exact v.map_sub_le (val_mul_bound hc'.le (he b hb')) (val_mul_bound (hv.1 b hb') (he c hc))

theorem CurveField.derivative_max [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (hv : CurvePlace F v) (d : Derivation F M M) :
    ∃ a : M, v a ≤ 1 ∧ ∀ x : M, v x ≤ 1 → v (d x) ≤ v (d a) := by
  classical
  obtain ⟨π,hπ,ho⟩ := uniformizer_order hv.1
  obtain ⟨R,⟨B,hB⟩,hr⟩ := h.affine_places (hv.transcendental (show placeOrder v π ≠ 0 by omega))
  have he := hr v hv ((order_pos _ hπ).mp (by omega)).le
  obtain ⟨a,ha,hm⟩ := exists_max_image (insert 0 B) (fun x => v (d x)) (insert_nonempty _ _)
  refine ⟨a,?_,fun x hx => affine_derivative_bound hB he (fun b hb =>
    hm b (mem_insert_of_mem hb)) hx⟩
  rcases mem_insert.mp ha with rfl|ha
  · rw [map_zero]; exact zero_le_one
  · exact he.1 a (hB ▸ Algebra.subset_adjoin ha)

end Septic
