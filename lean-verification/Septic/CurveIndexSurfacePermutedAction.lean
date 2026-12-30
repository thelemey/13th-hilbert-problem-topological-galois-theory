import Septic.CurveIndexSurfaceRestrict

/-! Записка 04. §7. Групповой закон на поле точки по действию на образующих. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open IntermediateField Motions
open scoped Classical IntermediateField
variable {C₀ E M I G : Type} [Field C₀] [Field E] [Field M] [Group G]
    [Algebra C₀ E] [Algebra E M] [Algebra C₀ M] [IsScalarTower C₀ E M]
    {x : I → M} {σ : E ≃ₐ[C₀] E} {τ : M ≃ₐ[C₀] M} {π : Equiv.Perm I}

theorem permuted_action (σ : G →* (E ≃ₐ[C₀] E)) (π : G →* Equiv.Perm I)
    (h : ∀ g, ∃ τ : M ≃ₐ[C₀] M, (∀ a, τ (algebraMap E M a) = algebraMap E M (σ g a)) ∧
      ∀ i, τ (x i) = x (π g i)) :
    let D := adjoin E (Set.range x)
    ∃ r : G →* (D ≃ₐ[C₀] D), (∀ g a, r g (algebraMap E D a) = algebraMap E D (σ g a)) ∧
      ∀ g i, r g (innerPoint E x i) = innerPoint E x (π g i) := by
  intro D
  choose τ hτ hz using h
  choose r hr he using fun g => restrict_permuted (hτ g) (hz g)
  have ho : r 1 = 1 := by
    apply parameter_ext (inner_generate E x)
    · intro a;rw [hr,map_one];rfl
    intro i;rw [he,map_one];rfl
  have hm (g l : G) : r (g*l) = r g * r l := by
    apply parameter_ext (inner_generate E x)
    · intro a
      change r (g*l) _ = r g (r l _)
      rw [hr,hr,hr,map_mul];rfl
    intro i
    change r (g*l) _ = r g (r l _)
    rw [he,he,he,map_mul];rfl
  exact ⟨⟨⟨r,ho⟩,hm⟩,hr,he⟩

end Septic.CurveIndex
