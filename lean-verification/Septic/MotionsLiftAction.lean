import Septic.MotionsBaseAction
import Septic.SectionGalois

/-! Записка 61. §6. Действие на конечном расширении согласовано с исходной группой Галуа над K. -/
namespace Septic.Motions
open IntermediateField Polynomial Module
open scoped Classical IntermediateField
variable {k K L M G : Type} [Field k] [Field K] [Field L] [Field M] [Group G]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    {n m d : ℕ} {x : Fin n → L} {f : K[X]}

variable [Algebra k M] [Algebra L M] [Algebra K M] [IsScalarTower K L M]

omit [Algebra k K] [Algebra k L] [IsScalarTower k K L] in
theorem lift_action (α : G ≃* (L ≃ₐ[K] L)) (τ : G →* (M ≃ₐ[k] M))
    (hτ : ∀ s l, τ s (algebraMap L M l) = algebraMap L M (α s l)) :
    ∃ γ : G →* (M ≃ₐ[K] M), (∀ s l, γ s (algebraMap L M l) = algebraMap L M (α s l)) ∧
      ∀ s z, γ s z = τ s z := by
  have he (s : G) (c : K) : (τ s).toRingEquiv (algebraMap K M c) = algebraMap K M c := by
    change τ s _ = _
    rw [IsScalarTower.algebraMap_apply K L M,hτ,(α s).commutes]
  let γ : G →* (M ≃ₐ[K] M) := {
    toFun := fun g => AlgEquiv.ofRingEquiv (he g)
    map_one' := by
      apply AlgEquiv.ext
      intro z
      change τ 1 z = z
      rw [map_one];rfl
    map_mul' := fun g h => by
      apply AlgEquiv.ext
      intro z
      change τ (g*h) z = τ g (τ h z)
      rw [map_mul];rfl }
  exact ⟨γ,hτ,fun _ _ => rfl⟩

end Septic.Motions
