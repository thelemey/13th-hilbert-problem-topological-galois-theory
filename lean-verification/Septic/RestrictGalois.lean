import Septic.FirstIntegral

/-! Записки 02, 39, 42. Ограничение автоморфизмов на устойчивое подполе.
Конечность над полем неподвижных элементов выводится из теоремы Артина. -/
namespace Septic
open IntermediateField MulAction
open scoped IntermediateField

variable {G C E M : Type} [Group G] [Field C] [Field E] [Field M]
    [Algebra C M] [Algebra E M] [Algebra C E] [IsScalarTower C E M]

def restricted (ρ : G →* (M ≃ₐ[E] M)) (D : IntermediateField C M)
    (hs : ∀ g, ∀ z ∈ D, ρ g z ∈ D) : G →* (D ≃ₐ[C] D) :=
  letI := restrictAction ρ D hs
  { toFun := fun g => AlgEquiv.ofRingEquiv (f := MulSemiringAction.toRingEquiv G D g)
      (fun a => Subtype.ext (show ρ g (algebraMap C M a) = algebraMap C M a by
        rw [IsScalarTower.algebraMap_apply C E M, (ρ g).commutes]))
    map_one' := by
      apply AlgEquiv.ext
      intro z
      exact one_smul G z
    map_mul' := fun g h => by
      apply AlgEquiv.ext
      intro z
      exact mul_smul g h z }

theorem galois_of_fixed {L : Type} [Field L] [Algebra C L]
    (H : Subgroup (L ≃ₐ[C] L)) [Finite H] (h : fixedField H = ⊥) :
    FiniteDimensional C L ∧ IsGalois C L ∧ H = ⊤ := by
  have hf : FiniteDimensional (fixedField H) L :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield H L) L)
  rw [h] at hf
  letI : FiniteDimensional C L := FiniteDimensional.trans C (⊥ : IntermediateField C L) L
  have ht : H = ⊤ := by rw [← fixingSubgroup_fixedField H,h,fixingSubgroup_bot]
  exact ⟨inferInstance, IsGalois.of_fixedField_eq_bot C L (ht ▸ h),ht⟩

variable [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))
    (D : IntermediateField C M) (hs : ∀ g, ∀ z ∈ D, ρ g z ∈ D)

include ρ hs in
theorem restricted_galois
    (hc : ∀ a : E, algebraMap E M a ∈ D → ∃ c : C, algebraMap C E c = a) :
    FiniteDimensional C D ∧ IsGalois C D ∧
      Function.Surjective (restricted ρ.toMonoidHom D hs) := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  let τ := restricted ρ.toMonoidHom D hs
  letI : Finite τ.range := Finite.of_surjective τ.rangeRestrict τ.rangeRestrict_surjective
  rw [← MonoidHom.range_eq_top]
  apply galois_of_fixed
  apply eq_bot_iff.mpr
  intro z hz
  have hz' : ∀ σ : M ≃ₐ[E] M, σ z = z := by
    intro σ
    obtain ⟨g,rfl⟩ := ρ.surjective σ
    exact congrArg Subtype.val ((mem_fixedField_iff _ _).mp hz (τ g) ⟨g,rfl⟩)
  obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hz'
  obtain ⟨c,rfl⟩ := hc a (ha.symm ▸ z.property)
  exact mem_bot.mpr ⟨c,Subtype.ext ((IsScalarTower.algebraMap_apply C E M c).trans ha)⟩

include ρ hs in
theorem restricted_faithful {z : M} (hz : z ∈ D)
    (hne : z ∉ (⊥ : IntermediateField E M)) :
    Function.Injective (restricted ρ.toMonoidHom D hs) ∧ adjoin E (D : Set M) = ⊤ := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  have hf := faithful_of_moved ρ D hs hz hne
  constructor
  · intro a b hab
    apply inv_mul_eq_one.mp
    have hh : restricted ρ.toMonoidHom D hs (a⁻¹*b) = 1 := by
      rw [map_mul,map_inv,hab,inv_mul_cancel]
    exact hf _ (fun x hx => congrArg Subtype.val (DFunLike.congr_fun hh (⟨x,hx⟩ : D)))
  · have hh : (adjoin E (D : Set M)).fixingSubgroup = ⊥ := by
      apply eq_bot_iff.mpr
      intro σ hσ
      obtain ⟨g,rfl⟩ := ρ.surjective σ
      have hg := hf g (fun x hx => (mem_fixingSubgroup_iff _ _).mp hσ x
        (subset_adjoin E (D : Set M) hx))
      rw [hg,map_one]
      exact Subgroup.one_mem _
    rw [← IsGalois.fixedField_fixingSubgroup (adjoin E (D : Set M)),hh,fixedField_bot]

end Septic
