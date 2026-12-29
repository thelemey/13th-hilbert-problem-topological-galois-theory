import Septic.ThresholdHurwitz
import Septic.SubfieldFG

/-! Записка 53. Оценка сверху для любого конечного подмножества мест. База конечного накрытия. -/
namespace Septic.Threshold
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : IntermediateField k M}
    {v : Valuation D ℤᵐ⁰} {w : Place k M}
    {S : Finset (Valuation D ℤᵐ⁰)} {T : Valuation D ℤᵐ⁰ → Finset (Place k M)}

theorem base_curve [FiniteDimensional D M] (h : CurveField k M) : CurveField k D := by
  refine ⟨top_fg (subfield_fg h.fg D),?_⟩
  have he := trdeg_add_eq k D (A:=M)
  rw [trdeg_eq_zero (R:=D),add_zero,h.trdeg] at he
  exact he

variable (r : Ramification D S T)
include r

theorem Ramification.disjoint : Set.PairwiseDisjoint (S : Set (Valuation D ℤᵐ⁰)) T := by
  intro i hi j hj hij
  exact disjoint_left.mpr fun w h₁ h₂ =>
    hij (((r.fiber i hi w).mp h₁).unique (r.valid i hi) (r.valid j hj) ((r.fiber j hj w).mp h₂))

theorem Ramification.total :
    (∑ w ∈ S.biUnion T, excess D w) =
      2 * (gapGenus k M:ℤ) - 2 - (finrank D M:ℤ) * (2 * (gapGenus k D:ℤ) - 2) := by
  rw [sum_biUnion r.disjoint,r.formula,add_sub_cancel_left]

theorem Ramification.sum_le [Finite (Aut D)] (U : Finset (Place k M)) :
    (∑ w ∈ U, excess D w) ≤ 2 * (gapGenus k M:ℤ) - 2 + 2 * finrank D M := by
  have he : (∑ w ∈ U, excess D w) = ∑ w ∈ U ∩ S.biUnion T, excess D w := by
    symm
    refine sum_subset inter_subset_left (fun w hw hn => ?_)
    exact by_contra fun hh => hn (mem_inter.mpr ⟨hw,r.support w hh⟩)
  rw [he]
  refine le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun w _ _ => excess_nonneg (D:=D) w)) ?_
  rw [r.total]
  nlinarith [mul_nonneg (Int.natCast_nonneg (finrank D M)) (Int.natCast_nonneg (gapGenus k D))]

end Septic.Threshold
