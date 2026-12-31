import Septic.SeriesHensel
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Derivative

/-! Записка 04. §2, лемма 3. Существование формального корня вспомогательной кубики. -/
namespace Septic.CurveIndex
open Polynomial
open scoped Classical
variable {R : Type} [CommRing R] {F : Type} [Field F] {a b c r s : F}
    {A B D u v : PowerSeries F}

def auxCubic (a b c z : R) : R := z^3 + a*z^2 + b*z + c
def auxSlope (a b z : R) : R := 3*z^2 + 2*a*z + b

noncomputable def arcPolynomial (a b c : R) : R[X] :=
  X^3 + (C a * X^2 + C b * X + C c)

theorem arcPolynomial_monic [Nontrivial R] (a b c : R) : (arcPolynomial a b c).Monic := by
  apply monic_X_pow_add
  compute_degree!

theorem arcPolynomial_eval (a b c z : R) :
    (arcPolynomial a b c).eval z = auxCubic a b c z := by
  simp [arcPolynomial,auxCubic,add_assoc]

theorem arcPolynomial_slope (a b c z : R) :
    (arcPolynomial a b c).derivative.eval z = auxSlope a b z := by
  simp [arcPolynomial,auxSlope,derivative_mul]
  ring

theorem auxCubic_map {S : Type} [CommRing S] (f : R →+* S) (a b c z : R) :
    f (auxCubic a b c z) = auxCubic (f a) (f b) (f c) (f z) := by
  simp [auxCubic]

open PowerSeries in
theorem arcCubic_lift
    (hr : auxCubic (constantCoeff A) (constantCoeff B) (constantCoeff D) r = 0)
    (hs : auxSlope (constantCoeff A) (constantCoeff B) r ≠ 0) :
    ∃ u, auxCubic A B D u = 0 ∧ constantCoeff u = r := by
  obtain ⟨u,hu,he⟩ := Curve.series_lift _ (arcPolynomial_monic A B D) r
    (by rw [arcPolynomial_eval,auxCubic_map,constantCoeff_C,hr])
    (by rw [arcPolynomial_slope,isUnit_iff_ne_zero];simpa [auxSlope] using hs)
  exact ⟨u,by rwa [arcPolynomial_eval] at hu,he⟩

end Septic.CurveIndex
