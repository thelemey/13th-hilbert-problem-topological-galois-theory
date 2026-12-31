import Septic.CurveIndexArcNoPoly
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Localization.FractionRing

/-! Записка 04. §2, лемма 3. Неприводимость остаточной кубики над полем рациональных функций. -/
namespace Septic.CurveIndex
open Polynomial
open scoped Classical
variable {R : Type} [CommRing R] {F : Type} [Field F] {a b d : F}
variable {K : Type} [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]

noncomputable def remPoly (t : R) : R[X] := arcPolynomial (3+t) (6+3*t+t^2) (10+6*t+3*t^2+t^3)

theorem rem_eval (t z : R) : (remPoly t).eval z = remCubic t z :=
  arcPolynomial_eval _ _ _ _

theorem rem_aeval (t : F) {M : Type} [Field M] [Algebra F M] (z : M) :
    aeval z (remPoly t) = remCubic (algebraMap F M t) z := by
  simp [remPoly,arcPolynomial,remCubic,map_ofNat,add_assoc]

theorem rem_degree (t : F) : (remPoly t).natDegree = 3 := by
  unfold remPoly arcPolynomial
  compute_degree!

theorem rem_no_rat [CharZero F] (z : K) :
    remCubic (algebraMap F[X] K X) z ≠ 0 := by
  intro h
  have hi : IsIntegral F[X] z := by
    refine ⟨remPoly X,arcPolynomial_monic _ _ _,?_⟩
    simpa [remPoly,arcPolynomial,remCubic,map_ofNat,add_assoc] using h
  obtain ⟨p,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  apply rem_no_poly p
  apply IsFractionRing.injective F[X] K
  simpa [remCubic,map_ofNat] using h

theorem rem_irreducible [CharZero F] :
    Irreducible (remPoly (algebraMap F[X] K X)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [rem_degree]
    decide
  intro z
  rw [IsRoot,rem_eval]
  exact rem_no_rat z

end Septic.CurveIndex
