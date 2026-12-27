import Septic.MovingPoles

/-! Записка 45. Число лакун не зависит от места. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}

variable {w : Valuation M ℤᵐ⁰} [CharZero M] [IsAlgClosed F] (h : CurveField F M)
include h

theorem CurveField.gap_bound (hv : CurvePlace F v) :
    GapBound F v {i | IsGap F v i}.ncard := by
  let ht := h.finite_gaps hv
  exact ⟨ht.toFinset,(Set.ncard_eq_toFinset_card _ ht).symm.le,
    fun _ hj => ht.mem_toFinset.mpr hj⟩

theorem CurveField.compare_gaps (hv : CurvePlace F v) (hw : CurvePlace F w) :
    {i | IsGap F w i}.ncard ≤ {i | IsGap F v i}.ncard := by
  classical
  by_cases hne : w = v
  · rw [hne]
  obtain ⟨n,hn,x,hp⟩ := (h.gap_bound hv).some_pole
  have hx := hp.transcendental hv hn
  obtain ⟨a,ha⟩ := h.residue hw (hp.2.2 w hw hne)
  let r := algebraMap F M a - x
  have hr : r ≠ 0 := fun he => shift_transcendental hx a (by change IsAlgebraic F r; rw [he];exact isAlgebraic_zero)
  have he : v (algebraMap F M a) < v x :=
    (hv.2 a).trans_lt ((order_neg v hp.1).mp (by rw [hp.2.1];omega))
  have ho : placeOrder v r = -(n:ℤ) := by
    unfold r placeOrder
    rw [v.map_sub_eq_of_lt_right he]
    exact hp.2.1
  obtain ⟨B,hB,hb⟩ := h.layer hx a
  rw [hp.degree hv hn h] at hb
  have hs : w ∈ B := (hB w).mpr ⟨hw,by rw [w.map_sub_swap];exact ha⟩
  have hj (t) (ht : t ∈ B) : 0 < placeOrder t r :=
    (order_pos t hr).mpr ((hB t).mp ht).2
  have ht := h.finite_gaps hw
  let T := ht.toFinset
  let m := T.sup id
  have hm (j) (hj' : j ∈ T) : IsGap F w j ∧ j ≤ m * (placeOrder w r).toNat := by
    have hu := hj w hs
    exact ⟨ht.mem_toFinset.mp hj', (le_sup (f := id) hj').trans
      (Nat.le_mul_of_pos_right _ (by omega))⟩
  have hd (t) (ht : CurvePlace F t) (ht' : t ∉ B) : (placeOrder t r).toNat = 0 := by
    have hu : ¬ 0 < placeOrder t r := fun hp' =>
      ht' ((hB t).mpr ⟨ht,(order_pos t hr).mp hp'⟩)
    omega
  have he' : ∑ t ∈ B, (placeOrder t r).toNat = n := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sum]
    exact (sum_congr rfl fun t ht => Int.toNat_of_nonneg (hj t ht).le).trans hb
  obtain ⟨R,hR,hr'⟩ := h.gap_bound hv
  rw [Set.ncard_eq_toFinset_card _ ht]
  exact (h.move_gaps hv hw hs hr ho hm hr' hd he').trans hR

theorem CurveField.gap_invariance (hv : CurvePlace F v) (hw : CurvePlace F w) :
    {i | IsGap F w i}.ncard = {i | IsGap F v i}.ncard :=
  le_antisymm (h.compare_gaps hv hw) (h.compare_gaps hw hv)

end Septic
