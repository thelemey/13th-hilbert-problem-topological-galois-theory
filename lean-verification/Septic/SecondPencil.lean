import Septic.PencilPair

/-! Записка 44, §9. После первого сечения g и h остаются
независимыми даже над алгебраическим замыканием нового поля констант. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {k F Ω : Type} [Field k] [Field F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
    {E : IntermediateField k Ω} {t f g h : Ω}

theorem free_double :
    Transcendental F⟮f,g⟯ h ↔ Transcendental F⟮f⟯⟮g⟯ h := by
  rw [← adjoin_simple_adjoin_simple]
  rfl

theorem commute_free {s r : Set Ω} (ht : Transcendental (adjoin (adjoin F s) r) t) :
    Transcendental (adjoin (adjoin F r) s) t := by
  change Transcendental ((adjoin (adjoin F r) s).restrictScalars F) t
  rw [adjoin_adjoin_comm]
  exact ht

theorem free_pair_reversed (hi : AlgebraicIndependent F ![f,g]) :
    AlgebraicIndependent F ![g,f] :=
  independent_pair_iff.mpr (pair_consequences hi)

theorem second_pencil [IsAlgClosed Ω] (hb : ∀ a : F, algebraMap F Ω a ∈ E)
    (hf : f ∈ E) (hg : g ∈ E) (hh : h ∈ E) (ht : Transcendental E t)
    (hi : AlgebraicIndependent F ![f,g]) (hn : Transcendental F⟮f,g⟯ h) :
    AlgebraicIndependent (algebraicClosure F⟮t,f+t*h⟯ Ω) ![g,h] := by
  have hp := pencil_pair hb hf hg hh ht hi
  have hu : Transcendental F⟮t,f+t*h⟯ g := free_double.mpr (pair_consequences hp).2
  have hv : AlgebraicIndependent F⟮g⟯ ![h,f] := independent_pair_iff.mpr
    ⟨(independent_pair_iff.mp hi).2,swap_free (free_double.mp hn)⟩
  have hw := pencil_pair (contains_adjoin hb (Set.singleton_subset_iff.mpr hg))
    hf hh hh ht (free_pair_reversed hv)
  have he : Transcendental F⟮t,f+t*h⟯⟮g⟯ h :=
    commute_free (free_double.mpr (pair_consequences hw).2)
  exact (free_pair_reversed (independent_pair_iff.mpr ⟨hu,he⟩)).extendScalars _

end Septic
