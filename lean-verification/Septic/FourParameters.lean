import Septic.SecondPencil

/-! Записка 44, §9. Два наклона и два свободных члена независимы
над полем исходной конфигурации, если там независимы f и g. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {k F Ω : Type} [Field k] [Field F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
    {E : IntermediateField k Ω} {t z u w f g h : Ω}

theorem four_free (ht : Transcendental F t) (hz : Transcendental F⟮t⟯ z)
    (hu : Transcendental F⟮t,z⟯ u) (hw : Transcendental F⟮t,z⟯⟮u⟯ w) :
    AlgebraicIndependent F ![w,u,z,t] := by
  let D := F⟮t,z⟯
  have ht' : t ∈ D := subset_adjoin F _ (by simp)
  have hz' : z ∈ D := subset_adjoin F _ (by simp)
  have hi := independent_pair_iff.mpr ⟨ht,hz⟩
  have hj : AlgebraicIndependent F ![u,z,t] := by
    refine free_cons hi ?_ hu
    intro i
    fin_cases i
    · exact hz'
    · exact ht'
  let B := D⟮u⟯.restrictScalars F
  apply free_cons (D := B) hj _ hw
  intro i
  fin_cases i
  · exact mem_adjoin_simple_self D u
  · exact D⟮u⟯.algebraMap_mem (⟨z,hz'⟩ : D)
  · exact D⟮u⟯.algebraMap_mem (⟨t,ht'⟩ : D)

theorem four_parameters [IsAlgClosed Ω] (hb : ∀ a : F, algebraMap F Ω a ∈ E)
    (hf : f ∈ E) (hg : g ∈ E) (hh : h ∈ E) (ht : Transcendental E t)
    (hu : Transcendental E⟮t⟯ u) (hi : AlgebraicIndependent F ![f,g]) :
    AlgebraicIndependent F ![g+u*h,u,f+t*h,t] := by
  let M := E⟮t⟯
  have hm {a : Ω} (ha : a ∈ E) : a ∈ M := M.algebraMap_mem (⟨a,ha⟩ : E)
  have ht' : t ∈ M := mem_adjoin_simple_self E t
  have hz' : f+t*h ∈ M := add_mem (hm hf) (mul_mem ht' (hm hh))
  have hd : ∀ a : F⟮t,f+t*h⟯, algebraMap F⟮t,f+t*h⟯ Ω a ∈ M :=
    contains_adjoin (fun a => hm (hb a))
      (Set.insert_subset_iff.mpr ⟨ht',Set.singleton_subset_iff.mpr hz'⟩)
  obtain ⟨hz,hw⟩ := pair_consequences (pencil_pair hb hf hg hh ht hi)
  exact four_free (transcendental_over ht (fun a => algebraic_mem_of (hb a))) hz
    (transcendental_over hu (fun a => algebraic_mem_of (hd a)))
    (pencil_translation hd (hm hg) (hm hh) hu (free_double.mpr hw))

end Septic
