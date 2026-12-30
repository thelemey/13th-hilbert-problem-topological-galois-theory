import Septic.PriceReduction
import Septic.TorusNormalLabels

/-! Записка 58. §4. Действие абсолютной группы Галуа на метках регулярного торсора. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct Nat
variable {k M P G : Type} [Field k] [Field M] [Field P]
    [Algebra k M] [Algebra k P] [Group G] [Finite G]
    {E : IntermediateField k M} {ρ : G →* (P ≃ₐ[k] P)} {j : P →ₐ[k] M}
    {d n : ℕ} {α : G →* Equiv.Perm (Fin n)} {x : Fin n → P} {y : Fin n → M}

theorem ambient_permutation (hu : Function.Injective ρ) (he : base ρ j ≤ E) :
    ∃ π : (M ≃ₐ[E] M) → G, ∀ σ a, σ (j a) = j (ρ (π σ) a) := by
  let C := fixedField ρ.range
  letI : Algebra C E := (toAuxiliary C j he).toAlgebra
  letI : Algebra C M := ((algebraMap E M).comp (algebraMap C E)).toAlgebra
  letI : IsScalarTower C E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra P M := j.toAlgebra
  letI : IsScalarTower C P M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  letI : IsGalois C P := IsGalois.of_fixed_field P ρ.range
  let e : G ≃* (P ≃ₐ[C] P) :=
    (MonoidHom.ofInjective hu).trans (FixedPoints.toAlgAutMulEquiv ρ.range P)
  let r := restrictRestrictAlgEquivMapHom C P E M
  refine ⟨fun σ => e.symm (r σ),fun σ a => ?_⟩
  change σ (j a) = j (e (e.symm (r σ)) a)
  rw [e.apply_symm_apply]
  exact ((σ.restrictScalars C).restrictNormal_commutes P a).symm

theorem action_labels [CharZero k] (hu : Function.Injective ρ) (α : G →* Equiv.Perm (Fin n)) :
    ∃ x : Fin n → P, Function.Injective x ∧ ∀ g i, ρ g (x i) = x (α g i) := by
  let C := fixedField ρ.range
  letI : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  letI : IsGalois C P := IsGalois.of_fixed_field P ρ.range
  letI : FiniteDimensional C P := (action_size hu).1
  letI : CharZero P := (RingHom.charZero_iff (algebraMap k P).injective).mp inferInstance
  let e : G ≃* (P ≃ₐ[C] P) :=
    (MonoidHom.ofInjective hu).trans (FixedPoints.toAlgAutMulEquiv ρ.range P)
  obtain ⟨z,hz,hg⟩ := normal_labels (α.comp e.symm.toMonoidHom)
  refine ⟨z,hz,fun g i => ?_⟩
  have hh := hg (e g) i
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,e.symm_apply_apply] at hh
  exact hh

end Septic.Price
