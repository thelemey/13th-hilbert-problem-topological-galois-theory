import Septic.IndexChange

/-! Записка 42, §§3–4. Неподвижное поле подгруппы, которая
изоморфно проектируется на группу Галуа первого сомножителя. -/
namespace Septic
open Module IntermediateField

variable {E M T G : Type} [Field E] [Field M] [Field T] [Group G]
    [Algebra E T] [Algebra E M] [Algebra M T]
    (α : G ≃* (M ≃ₐ[E] M)) (γ : G →* (T ≃ₐ[E] T))
    (h : ∀ g a, γ g (algebraMap M T a) = algebraMap M T (α g a))

include h in
theorem lift_action_injective : Function.Injective γ := by
  intro g g' he
  apply α.injective
  apply AlgEquiv.ext
  intro a
  apply (algebraMap M T).injective
  rw [← h,← h,he]

variable [FiniteDimensional E T]

omit [FiniteDimensional E T] in
include h in
theorem diagonal_meet [IsGalois E M] [FiniteDimensional E M] :
    MeetInBase E M (fixedField γ.range) T := by
  intro a ha
  obtain ⟨b,hb⟩ := ha
  have hh : algebraMap M T a ∈ fixedField γ.range := hb ▸ b.property
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  obtain ⟨g,rfl⟩ := α.surjective σ
  apply (algebraMap M T).injective
  rw [← h]
  exact (mem_fixedField_iff _ _).mp hh (γ g) ⟨g,rfl⟩

theorem galois_fixed (H : Subgroup (T ≃ₐ[E] T)) : IsGalois (fixedField H) T := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [finrank_fixedField_eq_card]
  exact Nat.card_congr (subgroupEquivAlgEquiv H).symm.toEquiv

include h in
theorem diagonal_action :
    ∃ π : G ≃* (T ≃ₐ[fixedField γ.range] T),
      ∀ g z, π g z = γ g z :=
  ⟨(MonoidHom.ofInjective (lift_action_injective α γ h)).trans
    (subgroupEquivAlgEquiv γ.range),fun _ _ => rfl⟩

include h in
theorem diagonal_generate :
    adjoin (fixedField γ.range) (Set.range (algebraMap M T)) = ⊤ := by
  let R := fixedField γ.range
  letI : IsGalois R T := galois_fixed _
  let U := adjoin R (Set.range (algebraMap M T))
  obtain ⟨π,hπ⟩ := diagonal_action α γ h
  have hu : U.fixingSubgroup = ⊥ := by
    apply eq_bot_iff.mpr
    intro σ hs
    obtain ⟨g,rfl⟩ := π.surjective σ
    have hg : α g = 1 := by
      apply AlgEquiv.ext
      intro a
      apply (algebraMap M T).injective
      rw [← h,← hπ]
      exact (mem_fixingSubgroup_iff _ _).mp hs _ (subset_adjoin R _ (Set.mem_range_self a))
    rw [α.injective (hg.trans (map_one α).symm),map_one]
    exact Subgroup.one_mem _
  exact (IsGalois.fixedField_fixingSubgroup U).symm.trans
    ((congrArg fixedField hu).trans fixedField_bot)

variable [IsScalarTower E M T]

include h in
theorem diagonal_degree [IsGalois E M] [FiniteDimensional E M] :
    finrank E (fixedField γ.range) = finrank M T := by
  have he : finrank (fixedField γ.range) T = finrank E M := by
    rw [finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank]
    exact Nat.card_congr ((MonoidHom.ofInjective
      (lift_action_injective α γ h)).symm.trans α).toEquiv
  apply Nat.mul_left_cancel (show 0 < finrank E M from finrank_pos)
  rw [finrank_mul_finrank E M T,mul_comm,← he,finrank_mul_finrank]

end Septic
