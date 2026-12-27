import Septic.BaseChange

/-! Реализация смены базы для двух подполей одного поля Ω. -/
namespace Septic
open IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (L E : IntermediateField K Ω)

/-- E·L, viewed as an intermediate field over E. -/
abbrev composite := adjoin E (L : Set Ω)

/-- The given copy of L embeds in E·L over K. -/
def toComposite : L →ₐ[K] composite L E :=
  inclusion (F := (composite L E).restrictScalars K) (subset_adjoin E (L : Set Ω))

theorem composite_generated :
    adjoin E (Set.range (toComposite L E)) = ⊤ := by
  let M := composite L E
  apply IntermediateField.map_injective M.val
  rw [adjoin_map]
  have hr : M.val '' Set.range (toComposite L E) = (L : Set Ω) := by
    ext x
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact a.property
    · intro hx
      exact ⟨_,⟨⟨x,hx⟩,rfl⟩,rfl⟩
  rw [hr]
  ext x
  constructor
  · intro hx
    exact ⟨⟨x,hx⟩,trivial,rfl⟩
  · rintro ⟨a,_,rfl⟩
    exact a.property

theorem composite_intersection (h : E ⊓ L = ⊥) (a : L)
    (ha : toComposite L E a ∈ Set.range (algebraMap E (composite L E))) :
    a ∈ Set.range (algebraMap K L) := by
  obtain ⟨b,hb⟩ := ha
  have he : (b : Ω) = (a : Ω) := congrArg Subtype.val hb
  have hi : (a : Ω) ∈ E ⊓ L := ⟨he ▸ b.property,a.property⟩
  rw [h] at hi
  obtain ⟨z,hz⟩ := mem_bot.mp hi
  exact ⟨z,Subtype.ext hz⟩

theorem isGalois_composite [IsGalois K L] : IsGalois E (composite L E) :=
  composite_galois (toComposite L E) (composite_generated L E)

/-- Explicit base change of a permutation representation. -/
theorem composite_action [IsGalois K L] [FiniteDimensional K L]
    (h : E ⊓ L = ⊥) {G I : Type} [Group G] [MulAction G I]
    (ρ : G ≃* (L ≃ₐ[K] L)) (x : I → L) (hx : ∀ g i, ρ g (x i) = x (g • i)) :
    ∃ π : G ≃* (composite L E ≃ₐ[E] composite L E),
      ∀ g i, π g (toComposite L E (x i)) = toComposite L E (x (g • i)) := by
  obtain ⟨e,he⟩ := base_change_equiv (toComposite L E) (composite_generated L E)
    (composite_intersection L E h)
  refine ⟨ρ.trans e.symm, fun g i => ?_⟩
  change e.symm (ρ g) (toComposite L E (x i)) = _
  rw [← he, e.apply_symm_apply, hx]

end Septic
