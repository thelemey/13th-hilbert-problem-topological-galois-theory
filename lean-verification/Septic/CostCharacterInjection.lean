import Septic.CostFixedValues

/-! Записка 60. §3. Каноническое вложение всей группы характеров в фактор группы значений. -/
namespace Septic.Cost
open Finset Torus
open scoped Classical
variable {k D B : Type} [Field k] [Field D] [Algebra k D] [CommGroup B]
    {τ : B →* (D ≃ₐ[k] D)} {V : ValuationSubring D} {χ ψ : B →* kˣ} {z u : Dˣ}

theorem HasWeight.class_one (hc : ConstantUnits k V) (hi : Inertial V τ) (hz : HasWeight τ χ z)
    (hu : valueClass V τ z = 1) : χ = 1 := by
  have he : unitValue V z ∈ fixedValues V τ := (QuotientGroup.eq_one_iff _).mp hu
  obtain ⟨a,ha,ha'⟩ := he
  have hv := hz.mul (fixed_iff.mp ha).inv
  have hw : HasWeight τ χ (z*a⁻¹) :=
    (show χ * (1 : B →* kˣ)⁻¹ = χ from MonoidHom.ext fun g => by simp) ▸ hv
  exact hw.unit hc hi (by rw [map_mul,map_inv,ha',mul_inv_cancel])

theorem character_injection [Finite B] (ht : Function.Injective τ)
    (hc : ConstantUnits k V) (hi : Inertial V τ) :
    ∃! e : (B →* kˣ) →* V.ValueGroupˣ ⧸ fixedValues V τ, Function.Injective e ∧
      ∀ χ z, HasWeight τ χ z → e χ = valueClass V τ z := by
  choose x hx using all_characters ht
  let e : (B →* kˣ) →* V.ValueGroupˣ ⧸ fixedValues V τ := {
    toFun := fun χ => valueClass V τ (x χ)
    map_one' := fixed_class (fixed_iff.mpr (hx 1))
    map_mul' := fun χ ψ => by
      rw [← map_mul]
      exact (hx (χ*ψ)).same V ((hx χ).mul (hx ψ)) }
  refine ⟨e,⟨?_,fun χ z hz => (hx χ).same V hz⟩,?_⟩
  · apply (injective_iff_map_eq_one _).mpr
    exact fun χ h => (hx χ).class_one hc hi h
  rintro φ ⟨_,hφ⟩
  exact MonoidHom.ext fun χ => hφ χ _ (hx χ)

end Septic.Cost
