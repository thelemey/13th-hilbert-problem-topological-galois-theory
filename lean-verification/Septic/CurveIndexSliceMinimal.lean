import Septic.CurveIndexSlicePoles

/-! Записка 04. §4. Неприводимость при переменном свободном члене. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}

noncomputable def sliceOver (k : Type) [Field k] [Algebra k M] (j : ℕ) (s : M) :
    Polynomial k⟮s⟯ := slicePoly j (⟨s,mem_adjoin_simple_self k s⟩ : k⟮s⟯)

theorem slice_zero (h : sliceValue j x = s) : aeval x (sliceOver k j s) = 0 := by
  simp only [sliceOver,slicePoly,map_sub,map_add,map_pow,aeval_X,aeval_C]
  exact sub_eq_zero.mpr h

variable [CharZero M] [IsAlgClosed k]

theorem slice_single (h : sliceValue j x = s) (hj : j < 7) (hc : CurveField k M)
    (hs : Transcendental k s) : finrank k⟮s⟯ k⟮s⟯⟮x⟯ = 7 := by
  haveI := finite_parameter hc.fg hc.trdeg (slice_trans hs h)
  have hl : k⟮s⟯ ≤ k⟮x⟯ := adjoin_simple_le_iff.mpr (h ▸ slice_member k j x)
  have he : k⟮s⟯⟮x⟯.restrictScalars k = k⟮x⟯ := by
    rw [restrictScalars_adjoin_eq_sup,sup_eq_right.mpr hl]
  have hu : finrank k⟮s⟯⟮x⟯ M = finrank k⟮x⟯ M :=
    congrArg (fun D : IntermediateField k M => finrank D M) he
  have hh := finrank_mul_finrank k⟮s⟯ k⟮s⟯⟮x⟯ M
  rw [hu] at hh
  rw [slice_ratio hj hc hs h] at hh
  exact Nat.eq_of_mul_eq_mul_right (finrank_pos (R:=k⟮x⟯) (M:=M)) hh

theorem slice_minimal (h : sliceValue j x = s) (hu : j < 7)
    (hc : CurveField k M) (hs : Transcendental k s) :
    sliceOver k j s = minpoly k⟮s⟯ x := by
  have hi : IsIntegral k⟮s⟯ x := ⟨sliceOver k j s,slice_monic hu _,slice_zero h⟩
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (slice_monic hu _)
  · exact minpoly.dvd _ _ (slice_zero h)
  rw [← IntermediateField.adjoin.finrank hi,slice_degree hu,slice_single h hu hc hs]

end Septic.CurveIndex
