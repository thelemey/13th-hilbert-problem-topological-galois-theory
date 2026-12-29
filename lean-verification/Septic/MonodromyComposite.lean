import Septic.MonodromyDescent

/-! Записка 53. Формула спуска для любого конечного действия. Восстановление композита по стабилизатору. -/
namespace Septic.Monodromy
open IntermediateField
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {Γ : Type} [Group Γ] [Finite Γ] {C : IntermediateField k X}
    (ρ : A7 →* (X ≃ₐ[k] X)) (σ : Γ →* (X ≃ₐ[k] X))
variable {σ} {Y : Type} [Field Y] [Algebra k Y] {τ : Γ →* (Y ≃ₐ[k] Y)}
    {j : Y →ₐ[k] X} {J H : Subgroup Γ}

theorem fixes_below (hi : Function.Injective σ) (H : Subgroup Γ) :
    fixes σ (below σ H) = H := by
  refine le_antisymm ?_ ((le_below σ).mp le_rfl)
  letI : Finite (H.map σ) := Finite.of_surjective
    (fun g : H => (⟨σ g.val,g.val,g.property,rfl⟩ : H.map σ)) (by
      rintro ⟨_,g,hg,rfl⟩
      exact ⟨⟨g,hg⟩,rfl⟩)
  intro g hg
  obtain ⟨r,hr,he⟩ := in_action (H.map σ) (σ g) hg
  exact hi he ▸ hr

theorem below_fixes (σ : Γ →* (X ≃ₐ[k] X)) (C : IntermediateField k X) :
    below σ (fixes σ C) = below σ ⊤ ⊔ C := by
  let F := fixedField σ.range
  have he : below σ ⊤ = F := by
    have hh : (⊤ : Subgroup Γ).map σ = σ.range := by
      ext t
      exact ⟨fun ⟨g,_,hg⟩ => ⟨g,hg⟩,fun ⟨g,hg⟩ => ⟨g,trivial,hg⟩⟩
    rw [below,hh]
  rw [he]
  refine le_antisymm ?_ (sup_le ?_ ((le_below σ).mpr le_rfl))
  · letI : Finite σ.range := Finite.of_surjective σ.rangeRestrict σ.rangeRestrict_surjective
    letI : IsGalois F X := IsGalois.of_fixed_field X σ.range
    letI : FiniteDimensional F X :=
      inferInstanceAs (FiniteDimensional (FixedPoints.subfield σ.range X) X)
    let D := extendScalars (show F ≤ F ⊔ C from le_sup_left)
    intro x hx
    change x ∈ D
    rw [← IsGalois.fixedField_fixingSubgroup D,mem_fixedField_iff]
    intro t ht
    obtain ⟨g,hg⟩ := in_action σ.range (t.restrictScalars k)
      (fun a ha => t.commutes (⟨a,ha⟩ : F))
    have hg' (a) : σ g a = t a := DFunLike.congr_fun hg a
    have hh : g ∈ fixes σ C := fun a ha =>
      (hg' a).trans ((mem_fixingSubgroup_iff _ _).mp ht _ ((show C ≤ F ⊔ C from le_sup_right) ha))
    exact (hg' x).symm.trans ((mem_fixedField_iff _ _).mp hx _ ⟨g,hh,rfl⟩)
  · rw [← he]
    exact (le_below σ).mpr (le_top.trans ((le_below σ).mp le_rfl))

omit [Finite Γ] in
theorem fixes_map (hj : ∀ g y, σ g (j y) = j (τ g y)) (D : IntermediateField k Y) :
    fixes σ (D.map j) = fixes τ D := by
  ext g
  constructor
  · intro h y hy
    apply j.injective
    exact (hj g y).symm.trans (h _ ⟨y,hy,rfl⟩)
  · rintro h _ ⟨y,hy,rfl⟩
    exact (hj g y).trans (congrArg j (h y hy))

theorem composite (hi : Function.Injective τ) (hj : ∀ g y, σ g (j y) = j (τ g y))
    (H : Subgroup Γ) :
    below σ H = below σ ⊤ ⊔ (below τ H).map j := by
  rw [← below_fixes,fixes_map hj,fixes_below hi]

theorem intersection_composite (hi : Function.Injective τ)
    (hj : ∀ g y, σ g (j y) = j (τ g y)) (J H : Subgroup Γ) :
    below σ J ⊓ below σ H = below σ ⊤ ⊔ (below τ J ⊓ below τ H).map j := by
  rw [← below_sup,← below_sup,composite hi hj]

end Septic.Monodromy
