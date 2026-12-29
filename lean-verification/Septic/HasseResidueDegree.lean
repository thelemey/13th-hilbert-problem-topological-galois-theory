import Septic.HasseResidueBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Записка 55. §7. Основное неравенство для любого конечного подрасширения поля вычетов и случай равенства. -/
namespace Septic.HasseWitt
open Finset IsLocalRing
variable {K M k : Type} [Field K] [Field M] [Field k] [Algebra K M]
    {V : ValuationSubring M} [Algebra k (Resid V)]
    {ι : Type} [Fintype ι] {u : ι → M} {z : ι → Resid V}

open IntermediateField Module
variable [FiniteDimensional K M] (h : BaseResidue K k V)
    (A : IntermediateField k (Resid V)) [FiniteDimensional k A]

theorem residue_basis :
    ∃ (u : Fin (finrank k A) → M) (z : Fin (finrank k A) → Resid V),
      (∀ i, Reduces V (u i) (z i)) ∧ LinearIndependent k z ∧ ∀ i, z i ∈ A := by
  let b := finBasis k A
  let z := A.val.toLinearMap ∘ b
  have hz : LinearIndependent k z :=
    b.linearIndependent.map' A.val.toLinearMap (LinearMap.ker_eq_bot.mpr A.val.injective)
  choose u hu using fun i => residue_surjective (R:=V) (z i)
  exact ⟨fun i => V.subtype (u i),z,fun i => ⟨u i,rfl,hu i⟩,hz,fun i => (b i).property⟩

include h

theorem BaseResidue.bound : finrank k A ≤ finrank K M := by
  obtain ⟨_,_,hu,hz,_⟩ := residue_basis A
  simpa only [Fintype.card_fin] using (h.independent hu hz).fintype_card_le_finrank

theorem BaseResidue.saturated (hn : finrank K M ≤ finrank k A) :
    finrank K M = finrank k A ∧ A = ⊤ := by
  obtain ⟨u,z,hu,hz,hA⟩ := residue_basis A
  refine ⟨le_antisymm hn (h.bound A),eq_top_iff.mpr ?_⟩
  intro a _
  obtain ⟨g,hg⟩ := h.residual_span hu hz (by rw [Fintype.card_fin];exact hn) a
  rw [← hg]
  apply sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact A.mul_mem (A.algebraMap_mem _) (hA i)

end Septic.HasseWitt
