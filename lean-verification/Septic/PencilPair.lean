import Septic.PencilTranslation

/-! Записка 44, §9. Сохранение независимости пары при замене
одной из координат общим членом пучка. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {k F Ω : Type} [Field k] [Field F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
    {E : IntermediateField k Ω} {t f g h : Ω}

theorem contains_adjoin (hb : ∀ a : F, algebraMap F Ω a ∈ E)
    {s : Set Ω} (hs : s ⊆ E) : ∀ a : adjoin F s, algebraMap (adjoin F s) Ω a ∈ E := by
  let L : IntermediateField F Ω := { E.toSubfield with algebraMap_mem' := hb }
  have he : adjoin F s ≤ L := adjoin_le_iff.mpr hs
  exact fun a => he a.property

theorem swap_free (ht : Transcendental F⟮f⟯⟮g⟯ t) :
    Transcendental F⟮g⟯⟮f⟯ t := by
  have he : (F⟮f⟯⟮g⟯).restrictScalars F = (F⟮g⟯⟮f⟯).restrictScalars F := by
    rw [adjoin_simple_adjoin_simple,adjoin_simple_adjoin_simple,Set.pair_comm]
  change Transcendental ((F⟮g⟯⟮f⟯).restrictScalars F) t
  rw [← he]
  exact ht

theorem external_free (hb : ∀ a : F, algebraMap F Ω a ∈ E)
    (hg : g ∈ E) (ht : Transcendental E t) (hi : Transcendental F g) :
    Transcendental F⟮t⟯ g :=
  exchange_transcendental hi (transcendental_over_adjoin ht
    (fun a => algebraic_mem_of (hb a)) (by rintro _ rfl; exact algebraic_mem_of hg))

theorem pencil_pair [IsAlgClosed Ω] (hb : ∀ a : F, algebraMap F Ω a ∈ E)
    (hf : f ∈ E) (hg : g ∈ E) (hh : h ∈ E) (ht : Transcendental E t)
    (hi : AlgebraicIndependent F ![f,g]) :
    AlgebraicIndependent F⟮t⟯ ![f+t*h,g] := by
  obtain ⟨hu,hv⟩ := independent_pair_iff.mp hi
  refine independent_pair_iff.mpr ⟨external_free hb hg ht hu,swap_free ?_⟩
  exact pencil_translation (contains_adjoin hb (Set.singleton_subset_iff.mpr hg))
    hf hh ht hv

theorem pair_consequences (hi : AlgebraicIndependent F ![f,g]) :
    Transcendental F f ∧ Transcendental F⟮f⟯ g := by
  obtain ⟨hu,hv⟩ := independent_pair_iff.mp hi
  exact ⟨hv.of_tower_top F,exchange_transcendental hu hv⟩

end Septic
