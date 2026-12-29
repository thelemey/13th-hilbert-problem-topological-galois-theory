import Septic.ThresholdWeight
import Septic.ThresholdBound
import Septic.ThresholdBranch
import Septic.GenusTwoSeven

/-! Записка 53. Безусловная оценка разности родов для действия A₇ и уточнения при положительном роде базы. -/
namespace Septic.Threshold
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : IntermediateField k M}
    {v : Valuation D ℤᵐ⁰} {w : Place k M}
    [CharZero k] [CharZero M] [IsAlgClosed k] [IsGalois D M] [FiniteDimensional D M]
    (π : A7 ≃* Aut D) (h : CurveField k M)

include π h

omit [CharZero M] [IsGalois D M] in
theorem inertia_limit (w : Place k M) : Nat.card (Ninety.inertia D w) ≤ 7 := by
  obtain ⟨g,hg⟩ := Ninety.generator (D:=D) (w:=w) h
  have ht := shape (π.symm g.val)
  rw [π.symm.orderOf_eq,Subgroup.orderOf_coe,hg] at ht
  unfold Shape at ht
  omega

theorem genus_bounds :
    gapGenus k D + 136 ≤ gapGenus k M ∧
    (gapGenus k D = 1 → gapGenus k D + 630 ≤ gapGenus k M) ∧
    (2 ≤ gapGenus k D → gapGenus k D + 2519 ≤ gapGenus k M) := by
  have hu := Descent.genus_two_seven_over h π
  obtain ⟨S,T,r⟩ := ramification (D:=D) h (base_curve h)
  have he : finrank D M = 2520 := by
    rw [← IsGalois.card_aut_eq_finrank,← Nat.card_congr π.toEquiv,order_A7]
  have hb := upper π h hu (S.biUnion T)
  rw [sum_biUnion r.disjoint] at hb
  have hf := r.formula
  rw [he,Nat.cast_ofNat] at hf
  refine Counts.gap (Counts.sum S _ _ ?_) hu hf hb
  intro v hv
  obtain ⟨e,hs,hi⟩ := r.exists_order h hv
  rw [he] at hs
  have hn : (T v).Nonempty := card_pos.mp (Nat.pos_of_ne_zero (fun h => by
    rw [h,zero_mul] at hs
    contradiction))
  obtain ⟨w,hw⟩ := hn
  have hl := inertia_limit π h w
  rw [hi w hw] at hl
  rw [r.weight h hv,he,Nat.cast_ofNat]
  refine branch (T v) (localGroup π) hl hs (fun u hu => ?_)
  exact (Nat.card_congr (localEquiv π u).toEquiv).trans (hi u hu)

theorem genus_gap : gapGenus k D + 136 ≤ gapGenus k M := (genus_bounds π h).1

theorem twice_gap : 272 ≤ 2 * (gapGenus k M - gapGenus k D) := by
  have hg := genus_gap π h
  omega

end Septic.Threshold
