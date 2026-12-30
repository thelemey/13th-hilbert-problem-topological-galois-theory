import Septic.PriceScalarValues
import Septic.PriceScalarFixed
import Septic.PriceCosetDescent

/-! Записка 58. §4. Перенос спуска с сохранением всех меток и регулярного действия. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
namespace Scalar
variable {k M : Type} [Field k] [Field M] [Algebra k M] {F E D : IntermediateField k M}
variable {P G : Type} [Field P] [Algebra k P] [Group G] {j : P →ₐ[k] M}
    {ρ : G →* (P ≃ₐ[k] P)} {n d : ℕ} {x : Fin n → P} {C : IntermediateField k M}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 95000
variable {σ : NewAction G j C}

theorem distinguish_change {L : IntermediateField k M} {π : (M ≃ₐ[E] M) → G}
    (h : C ≤ L) (hs : Distinguishes (modelOver L π).val) :
    Distinguishes (modelOver (extendScalars h) (E:=scalar C E) (π ∘ previous)).val := by
  intro i j hij
  obtain ⟨b,hb⟩ := hs i j hij
  obtain ⟨hl,ha⟩ := mem_modelOver.mp b.property
  exact ⟨⟨b.val,mem_modelOver.mpr ⟨hl,fun u => ha (previous u)⟩⟩,hb⟩

theorem small_values {he : base ρ j ≤ E} {π : (M ≃ₐ[E] M) → G}
    (hπ : ∀ (u : M ≃ₐ[E] M) a, u (j a) = j (ρ (π u) a))
    (hd : Descended ρ j he d) :
    ∃ L : IntermediateField k M, algebraicClosure k M ≤ L ∧ Algebra.trdeg k L ≤ d ∧
      Distinguishes (modelOver L π).val := by
  let B := fixedField ρ.range
  letI : Algebra B E := (toAuxiliary B j he).toAlgebra
  letI : Algebra B M := ((algebraMap E M).comp (algebraMap B E)).toAlgebra
  letI : IsScalarTower B E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨f,hf,hm⟩ := hd
  apply field_of_values (f:=f) hm
  intro a u g
  rw [hf,hπ,hf,map_mul,AlgEquiv.mul_apply]

theorem Extends.descended [CharZero M] [IsAlgClosed M] [Finite G]
    (h : Extends ρ σ) (hu : Function.Injective ρ) (hc : C ≤ algebraicClosure k M)
    {he : base ρ j ≤ E} (hd : Descended ρ j he d)
    (he' : base σ (joinField j C).val ≤ scalar C E) :
    Descended σ (joinField j C).val he' d := by
  obtain ⟨π,hπ⟩ := ambient_permutation hu he
  obtain ⟨L,hl,ht,hs⟩ := small_values hπ hd
  have hm := distinguish_change (hc.trans hl) hs
  exact induce_model (ι:=MonoidHom.id G) (h.faithful hu) Function.injective_id he'
    (fun u => h.induced u (hπ (previous u))) hm (small_over_constants (hc.trans hl) ht)

end Scalar

end Septic.Price
