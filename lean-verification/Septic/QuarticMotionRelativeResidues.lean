import Septic.QuarticMotionResidueBound

/-! Записка 62. §8. Реализация расширения вычетов в одном поле и вычисление относительной степени. -/
namespace Septic.QuarticMotion
open Module IntermediateField
open scoped Classical
variable {K M R : Type} [Field K] [Field M] [Field R] [Algebra K M]
    {V : ValuationSubring M} [Algebra R (Resid V)]
    {G : IntermediateField K M} {S : IntermediateField R (Resid V)}

variable {T : Type} [Field T] {σ : T →+* Resid V}

theorem relative_residues [FiniteDimensional K G]
    (hr : {a | ∃ x : K, Reduces V (algebraMap K M x) a} = Set.range (algebraMap R (Resid V)))
    (hs : {a | ∃ x ∈ G, Reduces V x a} = Set.range σ) :
    (adjoin R (Set.range σ) : Set (Resid V)) = Set.range σ ∧
    FiniteDimensional R (adjoin R (Set.range σ)) ∧
    finrank R (adjoin R (Set.range σ)) ≤ finrank K G := by
  have hb : HasseWitt.BaseResidue K R V := by
    intro x a ha
    exact show a ∈ Set.range (algebraMap R (Resid V)) from hr ▸
      (show a ∈ {a | ∃ x : K, Reduces V (algebraMap K M x) a} from ⟨x,ha⟩)
  have he (r : R) : algebraMap R (Resid V) r ∈ σ.fieldRange := by
    have hm : algebraMap R (Resid V) r ∈ Set.range (algebraMap R (Resid V)) :=
      Set.mem_range_self _
    rw [← hr] at hm
    obtain ⟨x,hx⟩ := hm
    change _ ∈ Set.range σ
    rw [← hs]
    exact ⟨_,G.algebraMap_mem x,hx⟩
  let S := σ.fieldRange.toIntermediateField he
  have eq : (adjoin R (Set.range σ) : Set (Resid V)) = Set.range σ :=
    Set.Subset.antisymm (show adjoin R (Set.range σ) ≤ S from
      adjoin_le_iff.mpr (fun _ hx => hx)) (subset_adjoin R _)
  refine ⟨eq,residue_bound hb ?_⟩
  intro a ha
  change a ∈ (adjoin R (Set.range σ) : Set (Resid V)) at ha
  rw [eq,← hs] at ha
  exact ha

end Septic.QuarticMotion
