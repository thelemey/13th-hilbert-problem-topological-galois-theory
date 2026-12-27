import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SeparableClosure

/-! Записки 02, 39. Смена базы в конечном расширении Галуа.
Модель композита задаётся порождением и двумя вложениями.
Не требуется конечность вспомогательного расширения E/K. -/

namespace Septic
open IntermediateField Polynomial

variable {K L E M : Type} [Field K] [Field L] [Field E] [Field M]
    [Algebra K L] [Algebra K E] [Algebra K M] [Algebra E M]
    [IsScalarTower K E M] [IsGalois K L]

/-- The composite E·L is Galois over E. -/
theorem composite_galois (j : L →ₐ[K] M) (gen : adjoin E (Set.range j) = ⊤) :
    IsGalois E M := by
  haveI : Algebra.IsSeparable E M := by
    apply (separableClosure.eq_top_iff E M).mp
    rw [← top_le_iff, ← gen, adjoin_le_iff]
    rintro _ ⟨x,rfl⟩
    exact mem_separableClosure_iff.mpr (IsSeparable.tower_top E
      (IsSeparable.map j j.injective (IsGalois.separable K x)))
  haveI : Normal E M := by
    apply normal_iff.mpr
    intro x
    refine ⟨Algebra.IsSeparable.isIntegral E x, splits_of_mem_adjoin E M
      (S := Set.range j) ?_ (gen.symm ▸ mem_top)⟩
    rintro _ ⟨a,rfl⟩
    have hs : (minpoly K (j a)).Splits (algebraMap K M) := by
      rw [minpoly.algHom_eq j j.injective, ← j.comp_algebraMap]
      exact splits_comp_of_splits _ _ (IsGalois.splits K a)
    have hm := minpoly.ne_zero ((IsGalois.integral K a).isAlgebraic.algHom j).isIntegral
    refine ⟨Algebra.IsSeparable.isIntegral E _, splits_of_splits_of_dvd _
      (Polynomial.map_ne_zero hm) ?_ (minpoly.dvd_map_of_isScalarTower K E (j a))⟩
    rwa [splits_map_iff, ← IsScalarTower.algebraMap_eq]
  exact ⟨⟩

/-- Restriction is injective for any composite, including when
the intersection is larger than the ground field. -/
theorem composite_restriction (j : L →ₐ[K] M) (gen : adjoin E (Set.range j) = ⊤) :
    ∃ r : (M ≃ₐ[E] M) →* (L ≃ₐ[K] L), Function.Injective r ∧
      ∀ σ a, j (r σ a) = σ (j a) := by
  letI : Algebra L M := j.toAlgebra
  letI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  let r := restrictRestrictAlgEquivMapHom K L E M
  have hr (σ : M ≃ₐ[E] M) (a : L) : j (r σ a) = σ (j a) :=
    (σ.restrictScalars K).restrictNormal_commutes L a
  have hi : Function.Injective r := by
    refine (injective_iff_map_eq_one _).mpr ?_
    intro σ hσ
    have hs : ∀ x ∈ Set.range j, σ x = x := by
      rintro _ ⟨a,rfl⟩
      rw [← hr, hσ]
      rfl
    apply AlgEquiv.ext
    intro x
    have hx : x ∈ adjoin E (Set.range j) := by rw [gen]; trivial
    refine adjoin_induction E (p := fun a _ => σ a = a) hs (fun a => σ.commutes a)
      ?_ ?_ ?_ hx
    · intro a b _ _ ha hb
      rw [map_add,ha,hb]
    · intro a _ ha
      rw [map_inv₀,ha]
    · intro a b _ _ ha hb
      rw [map_mul,ha,hb]
  exact ⟨r,hi,hr⟩

/-- The restriction is an isomorphism as soon as the two given
subfields intersect in K. The equation records compatibility on every root. -/
theorem base_change_equiv [FiniteDimensional K L] (j : L →ₐ[K] M)
    (gen : adjoin E (Set.range j) = ⊤)
    (inter : ∀ a : L, j a ∈ Set.range (algebraMap E M) → a ∈ Set.range (algebraMap K L)) :
    ∃ e : (M ≃ₐ[E] M) ≃* (L ≃ₐ[K] L), ∀ σ a, j (e σ a) = σ (j a) := by
  obtain ⟨r,hi,hr⟩ := composite_restriction j gen
  haveI : IsGalois E M := composite_galois j gen
  haveI : Finite (M ≃ₐ[E] M) := Finite.of_injective r hi
  haveI := IsGalois.finiteDimensional_of_finite E M
  have he : fixedField r.range = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    apply mem_bot.mpr
    apply inter a
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    rw [← hr, (mem_fixedField_iff _ _).mp ha (r σ) ⟨σ,rfl⟩]
  have hs : Function.Surjective r := by
    apply MonoidHom.range_eq_top.mp
    rw [← fixingSubgroup_fixedField r.range, he, fixingSubgroup_bot]
  exact ⟨MulEquiv.ofBijective r ⟨hi,hs⟩,hr⟩

end Septic
