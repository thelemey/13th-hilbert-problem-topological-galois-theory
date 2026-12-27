import Septic.SharpCubic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Septic.TraceBasis

/-! Записка 41, §12. Целый корень монической кубики можно
специализировать. Поэтому достаточно исключить корень одной
специализации даже при исчезновении некоторых знаменателей. -/
namespace Septic.Sharp
open Polynomial Module
open scoped IntermediateField

variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K]

noncomputable def poly (b c d : R) : R[X] := X^3 + C b * X^2 + C c * X + C d

theorem poly_monic [Nontrivial R] (b c d : R) : (poly b c d).Monic := by
  unfold poly
  rw [add_assoc,add_assoc]
  apply monic_X_pow_add
  compute_degree!

theorem eval_poly (b c d : R) (t : K) :
    aeval t (poly b c d) = monicValue (algebraMap R K b) (algebraMap R K c)
      (algebraMap R K d) t := by
  simp [poly,monicValue]

theorem map_monicValue {S : Type} [CommRing S] (f : R →+* S) (b c d t : R) :
    f (monicValue b c d t) = monicValue (f b) (f c) (f d) (f t) := by
  simp only [monicValue,map_add,map_mul,map_pow]

theorem specialize_root [IsDomain R] [IsIntegrallyClosed R] [IsFractionRing R K]
    {S : Type} [CommRing S] (φ : R →+* S) {b c d : R} {t : K}
    (ht : monicValue (algebraMap R K b) (algebraMap R K c) (algebraMap R K d) t = 0) :
    ∃ z, monicValue (φ b) (φ c) (φ d) z = 0 := by
  have hi : IsIntegral R t := ⟨poly b c d,poly_monic b c d,(eval_poly b c d t).trans ht⟩
  obtain ⟨u,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  rw [← map_monicValue] at ht
  have he := (IsFractionRing.injective R K) (ht.trans (map_zero _).symm)
  exact ⟨φ u,by rw [← map_monicValue,he,map_zero]⟩

theorem sharp_no_root [IsDomain R] [IsIntegrallyClosed R] [IsFractionRing R K]
    {k : Type} [Field k] [CharZero k] (φ : R →+* k[X]) {a b c d : R}
    (ha : φ a = lead X) (hb : φ b = second X) (hc : φ c = third X) (hd : φ d = last X)
    (t : K) :
    monicValue (algebraMap R K b) (algebraMap R K (c*a)) (algebraMap R K (d*a^2)) t ≠ 0 := by
  intro h
  obtain ⟨z,hz⟩ := specialize_root φ h
  rw [map_mul,map_mul,map_pow,ha,hb,hc,hd] at hz
  exact no_integral_root z hz

theorem irreducible_poly {b c d : K} (h : ∀ t, monicValue b c d t ≠ 0) :
    Irreducible (poly b c d) := by
  have he : (poly b c d).natDegree = 3 := by unfold poly; compute_degree!
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [he]; decide)
  intro x hx
  apply h x
  simpa [poly,monicValue,IsRoot] using hx

theorem three_dvd {b c d : K} (h : ∀ t, monicValue b c d t ≠ 0)
    {F : Type} [Field F] [Algebra K F] (t : F)
    (ht : monicValue (algebraMap K F b) (algebraMap K F c) (algebraMap K F d) t = 0) :
    3 ∣ finrank K F := by
  have he : aeval t (poly b c d) = 0 := (eval_poly b c d t).trans ht
  have hi : IsIntegral K t := ⟨poly b c d,poly_monic b c d,he⟩
  have hd : finrank K K⟮t⟯ = 3 := by
    rw [IntermediateField.adjoin.finrank hi,← minpoly.eq_of_irreducible_of_monic
      (irreducible_poly h) he (poly_monic b c d)]
    unfold poly
    compute_degree!
  exact ⟨finrank K⟮t⟯ F,by rw [← hd,finrank_mul_finrank]⟩

end Septic.Sharp
