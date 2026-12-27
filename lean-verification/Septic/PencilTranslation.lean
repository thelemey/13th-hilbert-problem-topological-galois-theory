import Septic.FreeParameter

/-! Записка 44, §9. Если f трансцендентна над базой, то f + t h
трансцендентна над базой с t. Доказательство использует сдвиг t ↦ t+1,
не требуя независимости h от f. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {k F Ω : Type} [Field k] [Field F] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] [Algebra F Ω] {E : IntermediateField k Ω} {t f h : Ω}

theorem parameter_translation (ht : Transcendental E t) :
    ∃ σ : Ω ≃+* Ω, (∀ a ∈ E, σ a = a) ∧ σ t = t+1 := by
  have hu : Transcendental E (t+1) := by
    intro he
    exact ht (by simpa using he.sub (isAlgebraic_one (R := E)))
  have he : t+1 ∈ E⟮t⟯ := add_mem (mem_adjoin_simple_self E t) (one_mem _)
  have he' : t ∈ E⟮t+1⟯ := by
    simpa using sub_mem (mem_adjoin_simple_self E (t+1)) (one_mem E⟮t+1⟯)
  obtain ⟨e,hc,hz⟩ := parameter_motion ht hu he he' (RingEquiv.refl E)
  obtain ⟨σ,hσ⟩ := extend_ambient (M := Ω) e
  refine ⟨σ,fun a ha => ?_,?_⟩
  · exact (hσ (algebraMap E E⟮t⟯ (⟨a,ha⟩ : E))).trans (congrArg Subtype.val (hc ⟨a,ha⟩))
  · exact (hσ ⟨t,mem_adjoin_simple_self E t⟩).trans hz

theorem pencil_translation (hb : ∀ a : F, algebraMap F Ω a ∈ E)
    (hf : f ∈ E) (hh : h ∈ E) (ht : Transcendental E t) (hi : Transcendental F f) :
    Transcendental F⟮t⟯ (f+t*h) := by
  have hu : Transcendental F⟮f⟯ t := transcendental_over_adjoin ht
    (fun a => algebraic_mem_of (hb a)) (by rintro _ rfl; exact algebraic_mem_of hf)
  have hn := exchange_transcendental hi hu
  obtain ⟨σ,hσ,hz⟩ := parameter_translation ht
  intro ha
  have ha' : IsAlgebraic F⟮t⟯ (σ (f+t*h)) := by
    apply transport_adjoin σ.toRingHom _ _ ha
    · intro a
      change IsAlgebraic F⟮t⟯ (σ _)
      rw [hσ _ (hb a)]
      exact algebraic_mem_of (F⟮t⟯.algebraMap_mem a)
    · intro a ha
      rw [Set.mem_singleton_iff.mp ha]
      change IsAlgebraic F⟮t⟯ (σ t)
      rw [hz]
      exact algebraic_mem_of (add_mem (mem_adjoin_simple_self F t) (one_mem _))
  rw [map_add,map_mul,hσ _ hf,hσ _ hh,hz] at ha'
  have hd : IsAlgebraic F⟮t⟯ h := by
    convert ha'.sub ha using 1
    ring
  have he := ha.sub ((algebraic_mem_of (mem_adjoin_simple_self F t)).mul hd)
  exact hn (by simpa using he)

end Septic
