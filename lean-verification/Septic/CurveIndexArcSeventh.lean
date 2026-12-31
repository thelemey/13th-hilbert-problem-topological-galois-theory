import Septic.CurveIndexArcCubic
import Mathlib.Tactic.LinearCombination

/-! Записка 04. §2, лемма 3. Существование и единственность нормирующего седьмого корня. -/
namespace Septic.CurveIndex
open PowerSeries
open scoped Classical
variable {R : Type} [CommRing R] {a b c r s t : R} {F : Type} [Field F]
    {A B D u v : F⟦X⟧}

theorem seventh_lift [CharZero F] {w : F⟦X⟧} {b : F}
    (hb : b^7 = constantCoeff w) (hn : b ≠ 0) : ∃ v : F⟦X⟧, v^7 = w ∧ constantCoeff v = b := by
  let P := Polynomial.X ^ 7 - Polynomial.C w
  have he : constantCoeff (P.eval (C b)) = 0 := by simp [P,hb]
  have hd : IsUnit (constantCoeff (P.derivative.eval (C b))) := by
    simp [P,isUnit_iff_ne_zero,hn,map_ofNat]
    norm_num
  obtain ⟨v,hv,hr⟩ := Curve.series_lift P (Polynomial.monic_X_pow_sub_C _ (by decide)) b he hd
  exact ⟨v,by simpa [P,sub_eq_zero] using hv,hr⟩

theorem seventh_unique [CharZero F] (he : u^7 = v^7)
    (hu : constantCoeff u = constantCoeff v) (hv : constantCoeff v ≠ 0) : u = v := by
  have hn : u^6 + u^5*v + u^4*v^2 + u^3*v^3 + u^2*v^4 + u*v^5 + v^6 ≠ 0 := by
    intro hz
    have hh := congrArg constantCoeff hz
    simp only [map_add,map_mul,map_pow,map_zero,hu] at hh
    apply mul_ne_zero (show (7:F) ≠ 0 by norm_num) (pow_ne_zero 6 hv)
    linear_combination hh
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (u-v)*(u^6 + u^5*v + u^4*v^2 + u^3*v^3 + u^2*v^4 +
    u*v^5 + v^6) = 0 from ?_)).resolve_right hn
  linear_combination he

end Septic.CurveIndex
