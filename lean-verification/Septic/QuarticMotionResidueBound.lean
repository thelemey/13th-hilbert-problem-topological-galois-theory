import Septic.HasseResidueIndependent
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Записка 62. §8. Неравенство степеней вычетов внутри общего поля. -/
namespace Septic.QuarticMotion
open Module IntermediateField
open scoped Classical
variable {K M R : Type} [Field K] [Field M] [Field R] [Algebra K M]
    {V : ValuationSubring M} [Algebra R (Resid V)]
    {G : IntermediateField K M} {S : IntermediateField R (Resid V)}

theorem residue_bound [FiniteDimensional K G] (hb : HasseWitt.BaseResidue K R V)
    (hs : ∀ a ∈ S, ∃ x ∈ G, Reduces V x a) :
    FiniteDimensional R S ∧ finrank R S ≤ finrank K G := by
  have bound (n : ℕ) (z : Fin n → S) (hz : LinearIndependent R z) : n ≤ finrank K G := by
    choose x hx hr using fun i => hs _ (z i).property
    let u : Fin n → G := fun i => ⟨x i,hx i⟩
    have hc := hz.map' S.val.toLinearMap (LinearMap.ker_eq_bot.mpr S.val.injective)
    have hi : LinearIndependent K u :=
      LinearIndependent.of_comp G.val.toLinearMap (hb.independent hr hc)
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  have hf : FiniteDimensional R S := by
    let b := Free.chooseBasis R S
    let ι := Free.ChooseBasisIndex R S
    cases finite_or_infinite ι with
    | inl h => exact Module.Finite.of_basis b
    | inr h =>
      let f : Fin (finrank K G + 1) → ι := fun i => Infinite.natEmbedding ι i.val
      have hi : Function.Injective f := (Infinite.natEmbedding ι).injective.comp Fin.val_injective
      exact False.elim (Nat.not_succ_le_self _ (bound _ _ (b.linearIndependent.comp f hi)))
  exact ⟨hf,bound _ _ (finBasis R S).linearIndependent⟩

end Septic.QuarticMotion
