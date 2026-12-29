import Septic.MonodromyFixed
import Septic.MonodromyTransport

/-! Записка 53. Действие на исходной кривой как группа Галуа и совместимость со всеми сопряжёнными вложениями. -/
namespace Septic.Monodromy
open IntermediateField
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {Γ : Type} [Group Γ] [Finite Γ] {C : IntermediateField k X}
    (ρ : A7 →* (X ≃ₐ[k] X)) (σ : Γ →* (X ≃ₐ[k] X))

variable {ρ σ}

theorem FaithfulCurve.group (h : FaithfulCurve ρ C) :
    ∃ (E : IntermediateField k C) (π : A7 ≃* (C ≃ₐ[E] C)),
      IsGalois E C ∧ ∀ g (x : C), (π g x).val = ρ g x.val := by
  let α := restricted ρ C h.stable
  have hi : Function.Injective α := by
    intro g r he
    apply inv_mul_eq_one.mp
    have hh : α (g⁻¹*r) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
    exact h.faithful _ (fun x hx => congrArg Subtype.val
      (DFunLike.congr_fun hh (⟨x,hx⟩ : C)))
  let H := α.range
  letI : Finite H := Finite.of_surjective α.rangeRestrict α.rangeRestrict_surjective
  let π : A7 ≃* (C ≃ₐ[fixedField H] C) :=
    (MonoidHom.ofInjective hi).trans (FixedPoints.toAlgAutMulEquiv H C)
  exact ⟨fixedField H,π,IsGalois.of_fixed_field C H,fun _ _ => rfl⟩

omit [Finite Γ] in
theorem compatible_conjugate {E : IntermediateField k C} {π : A7 ≃* (C ≃ₐ[E] C)}
    (hp : ∀ g (x : C), (π g x).val = ρ g x.val)
    (hc : ∀ g r x, ρ g (σ r x) = σ r (ρ g x)) (r : Γ) :
    Compatible π C.val ((σ r).toAlgHom.comp C.val) := by
  intro g
  refine ⟨ρ g,fun x => (hp g x).symm,fun x => ?_⟩
  change ρ g (σ r x.val) = σ r (π g x).val
  rw [hc,hp]

end Septic.Monodromy
