import Septic.Reduction

/-! Записка 61. §6. Действие на поле вычетов устойчивого нормирования и эквивариантность специализации. -/
namespace Septic.Motions
open IsLocalRing
open scoped Classical
variable {k E G : Type} [Field k] [Field E] [Group G] [Algebra k E]
    {ρ : G →* (E ≃ₐ[k] E)} {V : ValuationSubring E}

theorem move_residue (σ : E ≃ₐ[k] E) (hv : ∀ x, V.valuation (σ x) = V.valuation x) :
    ∃ e : Resid V ≃+* Resid V, ∀ {x z}, Reduces V x z → Reduces V (σ x) (e z) := by
  have hh (x : E) : σ x ∈ V ↔ x ∈ V := by
    rw [← V.valuation_le_one_iff,← V.valuation_le_one_iff,hv]
  let r : V ≃+* V := {
    toFun := fun x => ⟨σ x,(hh _).mpr x.property⟩
    invFun := fun x => ⟨σ.symm x,(hh _).mp (by rw [σ.apply_symm_apply];exact x.property)⟩
    left_inv := fun x => Subtype.ext (σ.symm_apply_apply _)
    right_inv := fun x => Subtype.ext (σ.apply_symm_apply _)
    map_mul' := fun x y => Subtype.ext (map_mul σ _ _)
    map_add' := fun x y => Subtype.ext (map_add σ _ _) }
  refine ⟨ResidueField.mapEquiv r,?_⟩
  rintro x z ⟨u,rfl,rfl⟩
  exact ⟨r u,rfl,by rw [ResidueField.mapEquiv_apply,ResidueField.map_residue];rfl⟩

theorem residue_action [Algebra k (Resid V)]
    (hk : ∀ c, Reduces V (algebraMap k E c) (algebraMap k (Resid V) c))
    (hv : ∀ σ x, V.valuation (ρ σ x) = V.valuation x) :
    ∃ τ : G →* (Resid V ≃ₐ[k] Resid V), ∀ σ {x z}, Reduces V x z → Reduces V (ρ σ x) (τ σ z) := by
  choose e he using fun σ => move_residue (ρ σ) (hv σ)
  have hc (σ : G) (c : k) : e σ (algebraMap k (Resid V) c) = algebraMap k (Resid V) c := by
    have hh := he σ (hk c)
    rw [(ρ σ).commutes] at hh
    exact hh.unique (hk c)
  let t (σ : G) : Resid V ≃ₐ[k] Resid V := { e σ with commutes' := hc σ }
  have ho : t 1 = 1 := by
    ext z
    obtain ⟨u,rfl⟩ := residue_surjective (R:=V) z
    have hu : Reduces V u.val (residue V u) := ⟨u,rfl,rfl⟩
    have hh := he 1 hu
    rw [map_one] at hh
    exact hh.unique hu
  have hm (σ τ : G) : t (σ*τ) = t σ * t τ := by
    ext z
    obtain ⟨u,rfl⟩ := residue_surjective (R:=V) z
    have hu : Reduces V u.val (residue V u) := ⟨u,rfl,rfl⟩
    have hh := he (σ*τ) hu
    rw [map_mul] at hh
    exact hh.unique (he σ (he τ hu))
  exact ⟨⟨⟨t,ho⟩,hm⟩,fun σ => he σ⟩

end Septic.Motions
