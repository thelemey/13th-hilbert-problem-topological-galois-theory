import Septic.ThresholdWeight
import Septic.PriceGenusRange
import Septic.PriceBranchLcm
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith

/-! Записка 58. §8. Кратности слоёв в формуле Римана–Гурвица и носитель НОК. -/
namespace Septic.Price
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : IntermediateField k M}
    {v : Valuation D ℤᵐ⁰} {w : Place k M}
    {S : Finset (Valuation D ℤᵐ⁰)} {T : Valuation D ℤᵐ⁰ → Finset (Place k M)}
    [CharZero k] [CharZero M] [IsAlgClosed k] [IsGalois D M] [FiniteDimensional D M]

theorem fiber_weights (h : CurveField k M) (r : Threshold.Ramification D S T) :
    ∃ e : Valuation D ℤᵐ⁰ → ℕ, ∀ v ∈ S,
      0 < e v ∧ (∃ w ∈ T v, Nat.card (Ninety.inertia D w) = e v) ∧
      (∀ w ∈ T v, Nat.card (Ninety.inertia D w) = e v) ∧
      (∑ w ∈ T v, Threshold.excess D w) = ((finrank D M - finrank D M / e v : ℕ) : ℤ) := by
  choose! e he he' using fun v hv => r.exists_order h (v:=v) hv
  refine ⟨e,fun v hv => ?_⟩
  have hh := he v hv
  have hp : 0 < (T v).card * e v := by rw [hh];exact finrank_pos
  have hc := Nat.pos_of_mul_pos_right hp
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_mul_pos_left hp)
  refine ⟨hc,⟨w,hw,he' v hv w hw⟩,he' v hv,?_⟩
  have hd : finrank D M / e v = (T v).card := by rw [← hh,Nat.mul_div_cancel _ hc]
  rw [r.weight h hv,hd,Nat.cast_sub (show (T v).card ≤ finrank D M from
    (Nat.le_mul_of_pos_right _ hc).trans_eq hh)]

theorem ramification_signature (h : CurveField k M) (r : Threshold.Ramification D S T) :
    ∃ es : List ℕ,
      (∀ i ∈ es, 2 ≤ i ∧ ∃ w : Place k M, Nat.card (Ninety.inertia D w) = i) ∧
      (∀ w : Place k M, Nat.card (Ninety.inertia D w) ≠ 1 →
        Nat.card (Ninety.inertia D w) ∈ es) ∧
      RH (finrank D M) (gapGenus k M) (gapGenus k D) es := by
  obtain ⟨e,he⟩ := fiber_weights h r
  let B := S.filter fun v => e v ≠ 1
  refine ⟨B.toList.map e,?_,?_,?_⟩
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hv',hn⟩ := mem_filter.mp (mem_toList.mp hv)
    obtain ⟨hp,⟨w,_,hw⟩,_⟩ := he v hv'
    exact ⟨by omega,w,hw⟩
  · intro w hw
    have hu : Threshold.excess D w ≠ 0 := by unfold Threshold.excess;omega
    obtain ⟨v,hv,hm⟩ := mem_biUnion.mp (r.support w hu)
    have hh := (he v hv).2.2.1 w hm
    exact List.mem_map.mpr ⟨v,mem_toList.mpr (mem_filter.mpr ⟨hv,hh ▸ hw⟩),hh.symm⟩
  · have hd : defects (finrank D M) (B.toList.map e) =
        ∑ v ∈ S, (finrank D M - finrank D M / e v) := by
      rw [defects,List.map_map,sum_map_toList]
      apply sum_subset (filter_subset _ _)
      intro v hv hn
      have hh : e v = 1 := by_contra fun hu => hn (mem_filter.mpr ⟨hv,hu⟩)
      simp [hh]
    have hr := r.formula
    rw [sum_congr rfl (fun v hv => (he v hv).2.2.2),← Nat.cast_sum] at hr
    rw [RH,hd]
    zify
    linarith

end Septic.Price
