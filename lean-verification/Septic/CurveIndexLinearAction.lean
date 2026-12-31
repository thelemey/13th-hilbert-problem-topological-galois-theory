import Septic.CurveIndexLinearRecover
import Septic.MotionsPointAction

/-! Записка 04. §7, лемма 4. Согласованное действие на поле точки без выбора согласованных продолжений. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField
open scoped Classical Matrix IntermediateField
variable {C₀ E M I : Type} [Field C₀] [Field E] [Field M] [Algebra C₀ E]
    [Algebra C₀ M] [Algebra E M] [IsScalarTower C₀ E M] [Fintype I] [DecidableEq I]
    {V : Matrix I I E} {B : Matrix I I C₀} {G : Type} [Group G]
    {σ : G →* (E ≃ₐ[C₀] E)} {R : G →* Matrix I I C₀} {x : I → M}
open Motions

theorem vector_action (hv : IsUnit V.det)
    (hV : ∀ g i j, σ g (V i j) = ∑ l, V i l * algebraMap C₀ E (R g l j))
    (hf : ∀ g, ∃ τ : M ≃+* M, (∀ a, τ (algebraMap E M a) = algebraMap E M (σ g a)) ∧
      ∀ i, τ ((changeMatrix M V *ᵥ x) i) = (changeMatrix M V *ᵥ x) i) :
    let D := adjoin E (Set.range x)
    ∃ ρ : G →* (D ≃ₐ[C₀] D), (∀ g a, ρ g (algebraMap E D a) = algebraMap E D (σ g a)) ∧
      ∀ g, ρ g ∘ innerPoint E x = changeMatrix D (R g⁻¹) *ᵥ innerPoint E x := by
  intro D
  let u := changeMatrix M V *ᵥ x
  have hh : ∃ ρ : G →* (D ≃ₐ[C₀] D), (∀ g a, ρ g (algebraMap E D a) = algebraMap E D (σ g a)) ∧
      ∀ g i (z : D), z.val = u i → ρ g z = z := by
    unfold D
    rw [← vector_generated hv x]
    obtain ⟨ρ,hρ,hu⟩ := point_action (z:=u) σ hf
    refine ⟨ρ,hρ,fun g i z hz => ?_⟩
    rw [show z = innerPoint E u i from Subtype.ext hz]
    exact hu g i
  obtain ⟨ρ,hρ,hu⟩ := hh
  refine ⟨ρ,hρ,vector_equivariant hv hV hρ (fun g i => hu g i _ ?_)⟩
  change D.val ((changeMatrix D V *ᵥ innerPoint E x) i) = _
  unfold u
  simp only [Matrix.mulVec,dotProduct,changeMatrix,Matrix.map_apply,map_sum,map_mul,D.val.commutes]
  rfl

end Septic.CurveIndex
