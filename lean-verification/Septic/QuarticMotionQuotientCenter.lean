import Septic.QuarticMotionPairLocalIff

/-! Записка 62. §7. Регулярность на карте с уравнениями, включая модель базы. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical IntermediateField.algebraAdjoinAdjoin
variable {k M R I : Type} [Field k] [Field M] [Algebra k M] [CommRing R] [Algebra k R]
    {V : ValuationSubring M} {s : I → M} {x : M} {η : R →ₐ[k] M}
open IsLocalRing
variable {B : Type} [CommRing B]

theorem quotient_center (hη : ∀ a, η a ∈ V) (hs : ∀ i, s i ∈ V)
    (L : Ideal (MvPolynomial I R))
    (hL : ∀ P ∈ L, MvPolynomial.eval₂Hom η.toRingHom s P = 0) :
    ∃ φ : (MvPolynomial I R ⧸ L) →+* V,
      (∀ P, (φ (Ideal.Quotient.mk L P) : M) = MvPolynomial.eval₂Hom η.toRingHom s P) ∧
      ∀ x, PairRegular V η s x ↔
        ∃ a : Localization.AtPrime (jointPrime φ), (evaluateJoint φ a : M) = x := by
  obtain ⟨ψ,hψ⟩ := evaluation_exists hη hs
  have hh (P : MvPolynomial I R) (hp : P ∈ L) : ψ P = 0 :=
    Subtype.ext ((hψ P).trans (hL P hp))
  let φ := Ideal.Quotient.lift L ψ hh
  have he (P : MvPolynomial I R) : (φ (Ideal.Quotient.mk L P) : M) =
      MvPolynomial.eval₂Hom η.toRingHom s P := hψ P
  exact ⟨φ,he,fun _ => pair_local_iff φ (Ideal.Quotient.mk L) Ideal.Quotient.mk_surjective he⟩

theorem no_joint_germs {D : Type} {z : D → M}
    (h : ¬ ∀ l, PairRegular V η s (z l))
    (hη : ∀ a, η a ∈ V) (hs : ∀ i, s i ∈ V)
    (L : Ideal (MvPolynomial I R))
    (hL : ∀ P ∈ L, MvPolynomial.eval₂Hom η.toRingHom s P = 0) :
    ∃ φ : (MvPolynomial I R ⧸ L) →+* V,
      (∀ P, (φ (Ideal.Quotient.mk L P) : M) = MvPolynomial.eval₂Hom η.toRingHom s P) ∧
      ¬ ∀ l, ∃ a : Localization.AtPrime (jointPrime φ), (evaluateJoint φ a : M) = z l := by
  obtain ⟨φ,hφ,he⟩ := quotient_center hη hs L hL
  exact ⟨φ,hφ,fun hh => h fun l => (he _).mpr (hh l)⟩

end Septic.QuarticMotion
