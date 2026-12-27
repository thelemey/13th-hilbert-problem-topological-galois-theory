import Septic.SmallStage
import Septic.OneSquare
import Septic.SlotAction

/-! Записка 41, §9. Совместное приведение двух дробей к нормальной
форме с явной проверкой группы на каждом шаге. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) {x : Label → L} (hρ : PermutesSeven ρ x)

include hρ

theorem adjoin_sqrt_stage (s : FullStage L E) {u : Ω} (hu : u^2 ∈ E) :
    ∃ B : IntermediateField k Ω, E ≤ B ∧ FullStage L B ∧ u ∈ B := by
  obtain ⟨π,_⟩ := stage_action ρ x hρ s.tower.le s.inter
  have hh : u^2 + ((0 : E) : Ω)*u + ((⟨-(u^2),E.neg_mem hu⟩ : E) : Ω) = 0 := by
    change u^2 + (0 : Ω)*u + -(u^2) = 0
    ring
  refine ⟨E⟮u⟯.restrictScalars k,?_,s.quadratic π _ _ hh,mem_adjoin_simple_self E u⟩
  exact fun a ha => E⟮u⟯.algebraMap_mem (⟨a,ha⟩ : E)

theorem both_normal (s : FullStage L E) {u v z : Ω}
    (hu : AfterSquareRoot E u z) (hv : AfterSquareRoot E v z) :
    ∃ B : IntermediateField k Ω, E ≤ B ∧ FullStage L B ∧
      (u ∉ B → OneSquare B u z) ∧ (v ∉ B → OneSquare B v z) := by
  obtain ⟨a,ha,h₁⟩ := hu
  obtain ⟨b,hb,h₂⟩ := hv
  obtain ⟨F,hef,sf,hf⟩ := adjoin_sqrt_stage ρ hρ s ha
  obtain ⟨B,hfb,sb,hg⟩ := adjoin_sqrt_stage ρ hρ sf (hef hb)
  have he := hef.trans hfb
  exact ⟨B,he,sb,h₁ B he (hfb hf),h₂ B he hg⟩

end Septic
