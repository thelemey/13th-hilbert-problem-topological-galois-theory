import Septic.MotionsRestrictToPoint

/-! Записка 61. §6. Продолжения образуют действие после ограничения на поле точки. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField
variable {k E M I G : Type} [Field k] [Field E] [Field M] [Group G]
    [Algebra k E] [Algebra E M] {z : I → M}

theorem inner_generate (E : Type) [Field E] [Algebra E M] (z : I → M) :
    adjoin E (Set.range (innerPoint E z)) = ⊤ := by
  let D := adjoin E (Set.range z)
  apply IntermediateField.map_injective D.val
  rw [adjoin_map,← Set.range_comp,show D.val ∘ innerPoint E z = z from rfl]
  change D = _
  ext x
  exact ⟨fun hx => ⟨⟨x,hx⟩,trivial,rfl⟩,by rintro ⟨b,_,rfl⟩;exact b.property⟩

theorem point_action [Algebra k M] [IsScalarTower k E M] (σ : G →* (E ≃ₐ[k] E))
    (h : ∀ g, ∃ τ : M ≃+* M, (∀ a, τ (algebraMap E M a) = algebraMap E M (σ g a)) ∧
      ∀ i, τ (z i) = z i) :
    let D := adjoin E (Set.range z)
    ∃ r : G →* (D ≃ₐ[k] D), (∀ g a, r g (algebraMap E D a) = algebraMap E D (σ g a)) ∧
      ∀ g i, r g (innerPoint E z i) = innerPoint E z i := by
  intro D
  choose τ hτ hz using h
  choose t ht he using fun g => restrict_to_point (τ g) (σ g).toRingEquiv (hτ g) (hz g)
  exact parameter_action σ (inner_generate E z) t ht he

end Septic.Motions
