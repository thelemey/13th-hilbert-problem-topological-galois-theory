import Septic.CostFixedValues
import Septic.HasseRestrictPlace

/-! Записка 60. §3. Ядро действия на устойчивом подполе и точное действие фактора. -/
namespace Septic.Cost
open Torus HasseWitt IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {D E : IntermediateField k Ω}
    {U A : Type} [Group U] [Group A] {σ : U →* (Ω ≃ₐ[k] Ω)}
    {V : ValuationSubring Ω}

theorem restricted_action (hs : ∀ g, ∀ z ∈ D, σ g z ∈ D)
    (π : U →* A) (hp : Function.Surjective π)
    (hk : ∀ g, (∀ z ∈ D, σ g z = z) ↔ π g = 1) :
    ∃ τ : A →* (D ≃ₐ[k] D), Function.Injective τ ∧
      ∀ g (z : D), (τ (π g) z).val = σ g z.val := by
  let f (g : U) : D →ₐ[k] D :=
    ((σ g).toAlgHom.comp D.val).codRestrict D.toSubalgebra (fun z => hs g _ z.property)
  have he (g : U) : Function.Bijective (f g) := by
    refine ⟨(f g).injective,fun z => ⟨f g⁻¹ z,Subtype.ext ?_⟩⟩
    change σ g (σ g⁻¹ z.val) = z.val
    rw [← AlgEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  let a : U →* (D ≃ₐ[k] D) := {
    toFun := fun g => AlgEquiv.ofBijective (f g) (he g)
    map_one' := AlgEquiv.ext fun z => Subtype.ext (show σ 1 z.val = z.val by rw [map_one];rfl)
    map_mul' := fun g h => AlgEquiv.ext fun z => Subtype.ext
      (show σ (g*h) z.val = σ g (σ h z.val) by rw [map_mul,AlgEquiv.mul_apply]) }
  have hh : π.ker ≤ a.ker := by
    intro g hg
    exact AlgEquiv.ext fun z => Subtype.ext ((hk g).mpr hg z.val z.property)
  let τ := π.liftOfSurjective hp ⟨a,hh⟩
  have ht (g) : τ (π g) = a g :=
    π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hp) ⟨a,hh⟩ g
  refine ⟨τ,?_,fun g z => by rw [ht];rfl⟩
  apply (injective_iff_map_eq_one _).mpr
  intro b hb
  obtain ⟨g,rfl⟩ := hp b
  rw [ht] at hb
  exact (hk g).mp fun z hz => congrArg Subtype.val (DFunLike.congr_fun hb (⟨z,hz⟩ : D))

end Septic.Cost
