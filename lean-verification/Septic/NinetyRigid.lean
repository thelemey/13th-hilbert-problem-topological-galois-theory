import Septic.ThresholdFaithful
import Septic.NinetyWitness
import Septic.PicardFactor

/-! Записка 52. Кривая рода 136 не имеет собственной фактор-кривой с точным действием A₇. -/
namespace Septic.Ninety
open IntermediateField Module Descent Diagram
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [Algebra k Ω]
    {K E C D : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x w t : Label → Ω} {a b c : Ω} {B : Quarter.Frame Ω} {l : k}

omit [CharZero Ω] in
theorem genus_min (h : SevenOver E D) (hc : CurveField k D) : 136 ≤ gapGenus k D := by
  let J := E ⊓ D
  let V := extendScalars (show J ≤ D from inf_le_right)
  obtain ⟨_,⟨π⟩⟩ := h
  exact Threshold.over (k:=k) (J:=J) (M:=V) hc π

omit [CharZero Ω] in
theorem rigid (hc : CurveField k C) (hg : gapGenus k C = 136) (hd : CurveField k D)
    (hi : D ≤ C) (hs : SevenOver E D) : D = C := by
  let V := extendScalars hi
  have hv : CurveField k V := hc
  letI : FiniteDimensional D V := Pic.finite_curve_extension hd hv
  have hh := hd.hurwitz_bound hv
  have hl := genus_min hs hd
  have hp : 0 < (finrank D V:ℤ) := by exact_mod_cast finrank_pos
  have hu : gapGenus k V = 136 := hg
  rw [hu] at hh
  have hb := mul_le_mul_of_nonneg_left (show 270 ≤ 2*(gapGenus k D:ℤ)-2 by omega) hp.le
  apply eq_of_degree_one hi
  rw [degree_eq hi]
  change finrank D V = 1
  omega

end Septic.Ninety
