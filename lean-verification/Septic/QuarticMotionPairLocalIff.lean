import Septic.QuarticMotionPairStalk

/-! Записка 62. §7. Вычисление всех элементов локального кольца совместного центра. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical IntermediateField.algebraAdjoinAdjoin
variable {k M R I : Type} [Field k] [Field M] [Algebra k M] [CommRing R] [Algebra k R]
    {V : ValuationSubring M} {s : I → M} {x : M} {η : R →ₐ[k] M}
open IsLocalRing
variable {B : Type} [CommRing B]

theorem evaluation_exists (hη : ∀ a, η a ∈ V) (hs : ∀ i, s i ∈ V) :
    ∃ φ : MvPolynomial I R →+* V, ∀ P, (φ P : M) = MvPolynomial.eval₂Hom η.toRingHom s P := by
  have hc : chartRing V (parameterImage η) s ≤ V.toSubring := by
    apply Subring.closure_le.mpr
    rintro a (⟨i,rfl⟩|⟨_,ha⟩)
    · exact hs i
    exact ha
  exact ⟨(MvPolynomial.eval₂Hom η.toRingHom s).codRestrict V.toSubring
    (fun P => hc (local_polynomial hη s P)),fun _ => rfl⟩

theorem pair_local_iff (φ : B →+* V) (f : MvPolynomial I R →+* B)
    (hf : Function.Surjective f)
    (he : ∀ P, (φ (f P) : M) = MvPolynomial.eval₂Hom η.toRingHom s P) :
    PairRegular V η s x ↔ ∃ a : Localization.AtPrime (jointPrime φ),
      (evaluateJoint φ a : M) = x := by
  constructor
  · rintro ⟨P,Q,d,hd,hd',rfl⟩
    have hh : φ (f Q) = d := Subtype.ext ((he Q).trans hd')
    let q : (jointPrime φ).primeCompl := ⟨f Q,fun h => by
      have hz : residue V (φ (f Q)) = 0 := RingHom.mem_ker.mp h
      rw [hh] at hz
      exact (residue_ne_zero_iff_isUnit d).mpr hd hz⟩
    let a := IsLocalization.mk' (Localization.AtPrime (jointPrime φ)) (f P) q
    have hv : φ (f P) = φ q * evaluateJoint φ a :=
      (IsLocalization.lift_mk'_spec (joint_unit φ) (f P) (evaluateJoint φ a) q).mp rfl
    have hu : φ q = d := hh
    refine ⟨a,?_⟩
    rw [← he,hv,hu]
    exact (mul_div_cancel_left₀ _ (show (d : M) ≠ 0 from (hd.map V.subtype).ne_zero)).symm
  rintro ⟨a,rfl⟩
  exact local_to_pair φ f hf he a

end Septic.QuarticMotion
