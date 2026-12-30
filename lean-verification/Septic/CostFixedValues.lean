import Septic.CostAllCharacters
import Septic.TorusCyclicUnit

/-! Записка 60. §3. Подгруппа значений инвариантов. Единичное значение собственной функции влечёт тривиальность характера. -/
namespace Septic.Cost
open Finset Torus
open scoped Classical
variable {k D B : Type} [Field k] [Field D] [Algebra k D] [CommGroup B]
    {τ : B →* (D ≃ₐ[k] D)} {V : ValuationSubring D} {χ ψ : B →* kˣ} {z u : Dˣ}

noncomputable def unitValue (V : ValuationSubring D) : Dˣ →* V.ValueGroupˣ :=
  Units.map V.valuation.toMonoidHom

theorem unitValue_surj (V : ValuationSubring D) : Function.Surjective (unitValue V) := by
  intro u
  obtain ⟨z,hz⟩ := V.valuation_surjective u.val
  have hn : z ≠ 0 := (map_ne_zero _).mp (hz.symm ▸ u.ne_zero)
  exact ⟨Units.mk0 z hn,Units.ext hz⟩

def fixedUnits (τ : B →* (D ≃ₐ[k] D)) : Subgroup Dˣ where
  carrier := {u | ∀ g, τ g u.val = u.val}
  one_mem' := fun g => map_one _
  mul_mem' := fun {z u} hz hu g => by rw [Units.val_mul,map_mul,hz g,hu g]
  inv_mem' := fun {z} hz g => by rw [Units.val_inv_eq_inv_val,map_inv₀,hz g]

theorem fixed_iff : z ∈ fixedUnits τ ↔ HasWeight τ 1 z := by
  simp only [HasWeight,MonoidHom.one_apply,Units.val_one,map_one,one_mul]
  rfl

noncomputable def fixedValues (V : ValuationSubring D) (τ : B →* (D ≃ₐ[k] D)) :
    Subgroup V.ValueGroupˣ := (fixedUnits τ).map (unitValue V)

noncomputable def valueClass (V : ValuationSubring D) (τ : B →* (D ≃ₐ[k] D)) :
    Dˣ →* V.ValueGroupˣ ⧸ fixedValues V τ :=
  (QuotientGroup.mk' _).comp (unitValue V)

theorem HasWeight.unit (hc : ConstantUnits k V) (hi : Inertial V τ) (hz : HasWeight τ χ z)
    (hu : unitValue V z = 1) : χ = 1 := by
  have hv : V.valuation z.val = 1 := congrArg Units.val hu
  exact MonoidHom.ext fun g => Units.ext (inertia_constant hc hi hv g (hz g))

theorem fixed_class (hz : z ∈ fixedUnits τ) : valueClass V τ z = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨z,hz,rfl⟩

theorem HasWeight.same (V : ValuationSubring D) (hz : HasWeight τ χ z)
    (hu : HasWeight τ χ u) : valueClass V τ z = valueClass V τ u := by
  rw [← div_eq_one,← map_div]
  apply fixed_class
  apply fixed_iff.mpr
  have h := hz.mul hu.inv
  rw [div_eq_mul_inv]
  exact (show χ * χ⁻¹ = (1 : B →* kˣ) from MonoidHom.ext fun g => by simp) ▸ h

end Septic.Cost
