import Septic.MonodromyDescent
import Septic.NormalDescent

/-! Записка 53. §7. Точечные стабилизаторы поля кривой и поля фактор-кривой совпадают. -/
namespace Septic.Monodromy
open IntermediateField
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {Γ : Type} [Group Γ] [Finite Γ] {C : IntermediateField k X}
    (ρ : A7 →* (X ≃ₐ[k] X)) (σ : Γ →* (X ≃ₐ[k] X))

variable {ρ σ} {E : IntermediateField k C} {π : A7 ≃* (C ≃ₐ[E] C)}

omit [Finite Γ] in
theorem fixes_quotient [IsGalois E C]
    (hp : ∀ g (x : C), (π g x).val = ρ g x.val)
    (hc : ∀ g r x, ρ g (σ r x) = σ r (ρ g x)) :
    fixes σ (E.map C.val) = fixes σ C := by
  apply le_antisymm
  · intro r hr
    letI : Algebra E X := (C.val.comp E.val).toRingHom.toAlgebra
    letI : IsScalarTower E C X := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let τ : X ≃ₐ[E] X := AlgEquiv.ofRingEquiv (f:=(σ r).toRingEquiv)
      (fun a => hr _ ⟨a.val,a.property,rfl⟩)
    have hτ (x : C) : (τ.restrictNormal C x).val = σ r x.val :=
      τ.restrictNormal_commutes C x
    have he : τ.restrictNormal C = 1 := by
      apply centerless_A7 π
      intro t
      obtain ⟨g,rfl⟩ := π.surjective t
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      change (π g (τ.restrictNormal C x)).val = (τ.restrictNormal C (π g x)).val
      rw [hp,hτ,hτ,hp,hc]
    intro x hx
    have hh := hτ (⟨x,hx⟩ : C)
    rw [he] at hh
    exact hh.symm
  · rintro r hr _ ⟨x,_,rfl⟩
    exact hr _ x.property

end Septic.Monodromy
