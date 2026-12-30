import Septic.QuarticMotionPairRegular
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Записка 62. §7. Локализация кольца карты в совместном центре. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical IntermediateField.algebraAdjoinAdjoin
variable {k M R I : Type} [Field k] [Field M] [Algebra k M] [CommRing R] [Algebra k R]
    {V : ValuationSubring M} {s : I → M} {x : M} {η : R →ₐ[k] M}
open IsLocalRing
variable {B : Type} [CommRing B]

def jointPrime (φ : B →+* V) : Ideal B := RingHom.ker ((residue V).comp φ)

instance joint_prime (φ : B →+* V) : (jointPrime φ).IsPrime := by
  exact RingHom.ker_isPrime ((residue V).comp φ)

theorem joint_unit (φ : B →+* V) (d : (jointPrime φ).primeCompl) :
    IsUnit (φ d) := by
  apply (residue_ne_zero_iff_isUnit _).mp
  intro he
  exact d.property (RingHom.mem_ker.mpr he)

noncomputable def evaluateJoint (φ : B →+* V) : Localization.AtPrime (jointPrime φ) →+* V :=
  IsLocalization.lift (joint_unit φ)

theorem local_to_pair (φ : B →+* V) (f : MvPolynomial I R →+* B)
    (hf : Function.Surjective f)
    (he : ∀ P, (φ (f P) : M) = MvPolynomial.eval₂Hom η.toRingHom s P)
    (a : Localization.AtPrime (jointPrime φ)) :
    PairRegular V η s (evaluateJoint φ a : M) := by
  obtain ⟨p,d,h⟩ := IsLocalization.mk'_surjective (jointPrime φ).primeCompl a
  obtain ⟨P,hP⟩ := hf p
  obtain ⟨Q,hQ⟩ := hf d
  refine ⟨P,Q,φ d,joint_unit φ d,?_,?_⟩
  · rw [← he,hQ]
  have hh : φ p = φ d * evaluateJoint φ a :=
    (IsLocalization.lift_mk'_spec (joint_unit φ) p (evaluateJoint φ a) d).mp
      (congrArg (evaluateJoint φ) h)
  have hn : (φ d : M) ≠ 0 := ((joint_unit φ d).map V.subtype).ne_zero
  rw [← he,hP,hh]
  exact (mul_div_cancel_left₀ _ hn).symm

end Septic.QuarticMotion
