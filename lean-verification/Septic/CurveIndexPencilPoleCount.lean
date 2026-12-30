import Septic.CurveIndexPencilPole
import Septic.CurveIndexPencilLabels
import Septic.NormCombination

/-! Записка 04. §§4, 7. Число полюсов и число единичных меток над бесконечностью. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}

theorem pencil_product (hz : sevenPolynomial z = pencil j s) : ∏ i, z i = s := by
  have hh := congrArg (eval 0) hz
  norm_num [sevenPolynomial,pointsPolynomial,eval_prod,pencil_eval,prod_neg,Label] at hh
  exact hh

theorem pencil_pole_count (hj : j = 1 ∨ j = 2)
    (hz : sevenPolynomial z = pencil j s) (hs : 1 < v s) :
    (univ.filter fun i => 1 < v (z i)).card = 7-j ∧
    (univ.filter fun i => v (z i) ≤ 1).card = j := by
  let P := univ.filter (fun i => 1 < v (z i))
  have hn : s ≠ 0 := by rintro rfl;simp at hs
  have he : placeOrder v s = ∑ i ∈ P, placeOrder v (z i) := by
    have hh := order_product (v:=v) univ z (fun i _ => (pencil_at hz i).nonzero hn)
    rw [pencil_product hz] at hh
    rw [hh]
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hu
    exact ((pencil_at hz i).unit hj hs (le_of_not_gt fun h => hu (mem_filter.mpr ⟨hi,h⟩))).1
  have hc : P.card = 7-j := by
    have hh : (↑(7-j):ℤ) * placeOrder v s = (P.card:ℤ)*placeOrder v s := by
      conv_lhs => rw [he,mul_sum]
      rw [sum_congr rfl (fun i hi => (pencil_at hz i).pole hj hs (mem_filter.mp hi).2),
        sum_const,nsmul_eq_mul]
    exact_mod_cast (mul_right_cancel₀ (order_of_pole v hs).ne hh).symm
  have hu : univ.filter (fun i => v (z i) ≤ 1) = univ \ P := by
    ext i
    simp [P]
  refine ⟨hc,?_⟩
  rw [hu,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hc]
  omega

end Septic.CurveIndex
