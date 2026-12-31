import Septic.CurveIndexArcCubic
import Mathlib.Tactic.LinearCombination

/-! Записка 04. §2, лемма 3. Единственность подъёма и симметрические функции трёх корней. -/
namespace Septic.CurveIndex
open PowerSeries
open scoped Classical
variable {R : Type} [CommRing R] {a b c r s t : R} {F : Type} [Field F]
    {A B D u v : F⟦X⟧}

def arcDiff (a b r s : R) : R := r^2 + r*s + s^2 + a*(r+s) + b

theorem arcDiff_vanish [IsDomain R] (hr : auxCubic a b c r = 0)
    (hs : auxCubic a b c s = 0) (hn : r ≠ s) : arcDiff a b r s = 0 := by
  apply (mul_eq_zero.mp (show (r-s) * arcDiff a b r s = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hn)
  calc
    _ = auxCubic a b c r - auxCubic a b c s := by unfold auxCubic arcDiff;ring
    _ = 0 := by rw [hr,hs,sub_zero]

theorem arc_unique (hu : auxCubic A B D u = 0) (hv : auxCubic A B D v = 0)
    (he : constantCoeff u = constantCoeff v)
    (hs : auxSlope (constantCoeff A) (constantCoeff B) (constantCoeff v) ≠ 0) : u = v := by
  by_contra hn
  apply hs
  rw [← map_zero (constantCoeff (R:=F)),← arcDiff_vanish hu hv hn]
  simp [arcDiff,auxSlope,he]
  ring

theorem arc_vieta [IsDomain R] (hr : auxCubic a b c r = 0) (hs : auxCubic a b c s = 0)
    (ht : auxCubic a b c t = 0) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    r+s+t = -a ∧ r*s+r*t+s*t = b ∧ r*s*t = -c := by
  have hh := arcDiff_vanish hr hs hrs
  have hi := arcDiff_vanish hr ht hrt
  unfold arcDiff at hh hi
  have ha : a = -(r+s+t) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hst)
    linear_combination hh - hi
  subst a
  have hb : b = r*s+r*t+s*t := by linear_combination hh
  subst b
  unfold auxCubic at hr
  exact ⟨(neg_neg _).symm,rfl,by linear_combination hr⟩

end Septic.CurveIndex
