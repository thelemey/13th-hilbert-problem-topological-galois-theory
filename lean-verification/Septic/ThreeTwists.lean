import Septic.TwistDescent
import Septic.TwistPreparation

/-! Записка 49, §4. После разметки трёх корней кубики
одного расширения степени не выше восьми хватает для устранения
всех трёх скручиваний с сохранением отмеченных нулей. -/
namespace Septic
open WeierstrassCurve IntermediateField Module
open Twist
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω] [IsAlgClosed Ω]
    {K F : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L) (hρ : PermutesSeven ρ y)

include hρ

theorem FullStage.untwist (s : FullStage L F) {ι : Type} [Fintype ι]
    (W : ι → WeierstrassCurve F) [∀ i, (W i).IsElliptic]
    (h₀ : ∀ i, (W i).j ≠ 0) (h₁ : ∀ i, (W i).j ≠ 1728) :
    ∃ D : IntermediateField F Ω, FullStage L (D.restrictScalars k) ∧
      FiniteDimensional F D ∧ finrank F D ≤ 2^Fintype.card ι ∧
      ∀ i, ∃ C : VariableChange D,
        C • (W i).baseChange D = (model (W i).j).baseChange D := by
  choose u hu hv using fun i => one_root Ω (W i) (h₀ i) (h₁ i)
  let D := adjoin F (Set.range u)
  obtain ⟨hh,hf,hd⟩ := FullStage.square_family ρ y hρ s u (fun i => ratio (W i)) hu
  exact ⟨D,hh,hf,hd,fun i => hv i D (subset_adjoin F _ (Set.mem_range_self i))⟩

theorem FullStage.three_twists (s : FullStage L F)
    (E : Type) [Field E] [Algebra E F] [Algebra E Ω] [IsScalarTower E F Ω]
    [FiniteDimensional E F] (hF : finrank E F ≤ 6)
    (W : Fin 3 → WeierstrassCurve F) [∀ i, (W i).IsElliptic]
    (h₀ : ∀ i, (W i).j ≠ 0) (h₁ : ∀ i, (W i).j ≠ 1728) :
    ∃ D : IntermediateField F Ω, FullStage L (D.restrictScalars k) ∧
      FiniteDimensional E D ∧ finrank F D ≤ 8 ∧ finrank E D ≤ 48 ∧
      ∀ i, ∃ C : VariableChange D,
        C • (W i).baseChange D = (model (W i).j).baseChange D := by
  obtain ⟨D,hD,hf,hd,ht⟩ := FullStage.untwist ρ y hρ s W h₀ h₁
  rw [Fintype.card_fin] at hd
  refine ⟨D,hD,FiniteDimensional.trans E F D,hd,?_,ht⟩
  rw [← finrank_mul_finrank E F D]
  exact Nat.mul_le_mul hF hd

end Septic
