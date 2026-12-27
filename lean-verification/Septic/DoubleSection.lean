import Septic.StableAdjoin

/-! Записка 44, §9. Два общих сечения. На каждом шаге поле
констант можно алгебраически замкнуть, сохранив исходное действие
на выбранных элементах. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    {E : IntermediateField F Ω} {f g h t u : Ω}

theorem fresh_parameter (hf : f ∈ E) (hh : h ∈ E) (hu : Transcendental E⟮t⟯ u) :
    Transcendental (adjoin (algebraicClosure F⟮t,f+t*h⟯ Ω)
      (Set.range (algebraMap E Ω))) u := by
  let M := E⟮t⟯
  have hm {a : Ω} (ha : a ∈ E) : a ∈ M := M.algebraMap_mem (⟨a,ha⟩ : E)
  have ht : t ∈ M := mem_adjoin_simple_self E t
  apply transcendental_over_adjoin hu
  · intro a
    have ha : IsAlgebraic F⟮t,f+t*h⟯ (a : Ω) := mem_algebraicClosure_iff.mp a.property
    apply algebraic_adjoin_of (fun b => algebraic_mem_of (hm (E.algebraMap_mem b))) _ ha
    intro b hb
    rcases hb with rfl|hs
    · exact algebraic_mem_of ht
    · rw [Set.mem_singleton_iff.mp hs]
      exact algebraic_mem_of (add_mem (hm hf) (mul_mem ht (hm hh)))
  · rintro _ ⟨a,rfl⟩
    exact algebraic_mem_of (hm a.property)

variable [IsAlgClosed F] [IsAlgClosed Ω] [CharZero Ω]

theorem double_section (hf : f ∈ E) (hg : g ∈ E) (hh : h ∈ E)
    (hi : AlgebraicIndependent F ![f,g]) (hn : Transcendental F⟮f,g⟯ h)
    (ht : Transcendental E t) (hu : Transcendental E⟮t⟯ u)
    (e : E ≃ₐ[F] E) (h₁ : (e ⟨f,hf⟩ : Ω) = f)
    (h₂ : (e ⟨g,hg⟩ : Ω) = g) (h₃ : (e ⟨h,hh⟩ : Ω) = h) :
    ∃ τ : Ω ≃+* Ω, (∀ a : E, τ a = (e a : Ω)) ∧
      ∀ b : Ω, IsAlgebraic F⟮t,f+t*h⟯⟮u,g+u*h⟯ b → τ b = b := by
  let D := F⟮t,f+t*h⟯
  let B := algebraicClosure D Ω
  letI : IsAlgClosed B := (algebraicClosure.isAlgClosure D Ω).isAlgClosed
  let S := adjoin B (Set.range (algebraMap E Ω))
  have hi' : AlgebraicIndependent F ![f,h] := by
    apply free_pair_reversed
    exact independent_pair_iff.mpr ⟨hi.transcendental 0,
      (free_double.mp hn).of_tower_top F⟮f⟯⟩
  obtain ⟨σ,hσ,hb⟩ := lift_section_inside hf hh hi' ht e h₁ h₃
  have hc (a : B) : σ (algebraMap B Ω a) = algebraMap B Ω a :=
    hb a (mem_algebraicClosure_iff.mp a.property)
  obtain ⟨μ,hμ⟩ := action_over_constants σ e.toRingEquiv hc hσ
  have hs (a : E) : (a : Ω) ∈ S := subset_adjoin B _ (Set.mem_range_self a)
  have hg' := hs ⟨g,hg⟩
  have hh' := hs ⟨h,hh⟩
  have hμg : (μ ⟨g,hg'⟩ : Ω) = g := (hμ _).trans ((hσ ⟨g,hg⟩).trans h₂)
  have hμh : (μ ⟨h,hh'⟩ : Ω) = h := (hμ _).trans ((hσ ⟨h,hh⟩).trans h₃)
  have hj := second_pencil E.algebraMap_mem hf hg hh ht hi hn
  have hz := fresh_parameter hf hh hu
  obtain ⟨τ,hτ,hd⟩ := lift_section_inside hg' hh' hj hz μ hμg hμh
  refine ⟨τ,fun a => (hτ ⟨a,hs a⟩).trans ((hμ _).trans (hσ a)),fun b hx => hd b ?_⟩
  apply algebraic_adjoin_of _ _ hx
  · intro a
    exact algebraic_mem_of (B⟮u,g+u*h⟯.algebraMap_mem (algebraMap D B a))
  · exact fun a ha => algebraic_mem_of (subset_adjoin B _ ha)

end Septic
