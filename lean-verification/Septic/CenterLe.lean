import Septic.IntersectionLift
import Septic.NormalAll

/-! Записка 50. Тривиальность центра даёт включение в нижний композит. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter
variable {K E : IntermediateField k M} {B G : Frame M} {x y : Label → M}

variable [IsAlgClosed M] [CharZero M]
    {J U W : IntermediateField k M} {V : IntermediateField J M} [IsGalois J V]

theorem center_le (π : A7 ≃* (V ≃ₐ[J] V))
    (hu : J ≤ U) (hw : J ≤ W) (hi : W ⊓ V.restrictScalars k = J)
    (hc : ∀ σ τ : M ≃ₐ[J] M, (∀ x ∈ U, σ x = x) → (∀ x ∈ W, τ x = x) →
      ∀ x ∈ V, σ (τ x) = τ (σ x)) :
    V.restrictScalars k ≤ U := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite J V
  intro x hx
  apply fixed_over
  intro σ
  let φ := lowerAut hu σ
  have he : φ.restrictNormal V = 1 := by
    apply centerless_A7 π
    intro g
    obtain ⟨τ,hτ,ht⟩ := intersection_lift hw hi g
    rw [← ht]
    apply AlgEquiv.ext
    intro z
    apply Subtype.ext
    change (τ.restrictNormal V (φ.restrictNormal V z)).val =
      (φ.restrictNormal V (τ.restrictNormal V z)).val
    have hh := hc φ τ (fun v hv => σ.commutes (⟨v,hv⟩ : U)) hτ _ z.property
    exact (τ.restrictNormal_commutes V _).trans ((congrArg τ
      (φ.restrictNormal_commutes V z)).trans (hh.symm.trans ((congrArg φ
      (τ.restrictNormal_commutes V z)).symm.trans (φ.restrictNormal_commutes V _).symm)))
  have ht := φ.restrictNormal_commutes V (⟨x,hx⟩ : V)
  rw [he] at ht
  exact ht.symm

end Septic.Descent
