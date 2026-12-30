import Septic.PriceEquivariant
import Septic.PriceAnyLabels

/-! Записка 58. §4. Факториальная верхняя граница для полного торсора любой группы с точным действием на n буквах. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct Nat
variable {k M P G : Type} [Field k] [Field M] [Field P]
    [Algebra k M] [Algebra k P] [Group G] [Finite G]
    {E : IntermediateField k M} {ρ : G →* (P ≃ₐ[k] P)} {j : P →ₐ[k] M}
    {d n : ℕ} {α : G →* Equiv.Perm (Fin n)} {x : Fin n → P} {y : Fin n → M}

omit [Finite G] in
theorem label_coefficients (j : P →ₐ[k] M) (hx : ∀ g i, ρ g (x i) = x (α g i)) :
    unorderedField k (j ∘ x) ≤ base ρ j := by
  rw [← unordered_map]
  apply IntermediateField.map_mono
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  apply (mem_fixedField_iff _ _).mpr
  rintro _ ⟨g,rfl⟩
  exact points_invariant (ρ g).toRingEquiv.toRingHom (α g) (hx g) i

variable [CharZero k] [CharZero M] [IsAlgClosed M]

theorem torsor_upper (j : P →ₐ[k] M) (hu : Function.Injective ρ)
    (hi : Function.Injective α) (hd : 1 ≤ d) (hn : d ≤ n-2) :
    ∃ (E : IntermediateField k M) (he : base ρ j ≤ E),
      0 < extensionDegree (base ρ j) E ∧ extensionDegree (base ρ j) E ≤ (n-d-1)! ∧
      Descended ρ j he d := by
  obtain ⟨x,hx,hg⟩ := action_labels hu α
  obtain ⟨E,z,he,hp,hb,hj,ht,hσ⟩ := bounded_labels (j.injective.comp hx)
    (label_coefficients j hg) hd hn
  exact ⟨E,he,hp,hb,of_labels hu he hi hj ht hg hσ⟩

theorem symmetric_upper (j : P →ₐ[k] M)
    {σ : Equiv.Perm (Fin n) →* (P ≃ₐ[k] P)} (hu : Function.Injective σ) (hn : 3 ≤ n) :
    ∃ (E : IntermediateField k M) (he : base σ j ≤ E),
      0 < extensionDegree (base σ j) E ∧ extensionDegree (base σ j) E ≤ (n-2)! ∧
      Descended σ j he 1 := by
  have hi : Function.Injective (MonoidHom.id (Equiv.Perm (Fin n))) := Function.injective_id
  simpa only [Nat.sub_sub] using torsor_upper j hu hi (le_refl 1) (by omega)

end Septic.Price
