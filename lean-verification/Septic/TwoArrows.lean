import Septic.QuadraticLink
import Septic.RationalImages

/-! Записка 41, лемма 5 в обозначениях башни. Две стрелки
с общим значением строятся после одного допустимого шага.
Числители и знаменатели имеют степень не выше двух. -/
namespace Septic
open Module IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {K E : IntermediateField k Ω}
    {L : IntermediateField K Ω} [CharZero Ω] [IsAlgClosed Ω] [IsGalois K L]

theorem two_arrows (s : FullStage L E) (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E))
    {A : IntermediateField E Ω} [FiniteDimensional E A] (ha : finrank E A = 7)
    {x y : A} (hx : x ∉ (⊥ : IntermediateField E A)) (hy : y ∉ (⊥ : IntermediateField E A)) :
    ∃ B : IntermediateField E Ω, FullStage L (B.restrictScalars k) ∧
      Step E (B.restrictScalars k) ∧ FiniteDimensional E B ∧ finrank E B ≤ 3 ∧
      ∃ z : Ω, z ∉ (⊥ : IntermediateField B Ω) ∧ RationalImage B (x : Ω) z ∧
        RationalImage B (y : Ω) z := by
  obtain ⟨B,hF,hs,hb,hl,hr⟩ := quadratic_link_stage s π ha hx hy
  exact ⟨B,hF,hs,hb,hl,hr.images⟩

end Septic
