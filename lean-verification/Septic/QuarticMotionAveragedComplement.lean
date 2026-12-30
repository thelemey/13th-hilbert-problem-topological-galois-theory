import Septic.QuarticMotionAverageProjector

/-! Записка 62. §6. Усреднение проекции на инвариантное подпространство. -/
namespace Septic.QuarticMotion
open Finset Representation LinearMap Module
open scoped Classical TensorProduct
variable {k G V : Type} [Field k] [CharZero k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V}

omit [CharZero k] [Fintype G] in
theorem cancel_action (ρ : Representation k G V) (g : G) (x : V) :
    ρ g (ρ g⁻¹ x) = x := by
  rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]

omit [CharZero k] [Fintype G] in
theorem fixed_identity (ρ : Representation k G V) :
    (1 : Module.End k V) ∈ commonFixed (ρ.linHom ρ) := by
  intro g
  apply LinearMap.ext
  exact cancel_action ρ g

theorem averaged_complement (W : Submodule k V)
    (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) :
    ∃ P : Module.End k V, P ∈ commonFixed (ρ.linHom ρ) ∧ IsProj W P := by
  obtain ⟨U,hu⟩ := W.exists_isCompl
  let P := Submodule.IsCompl.projection hu
  refine ⟨_,(symmetrize_proj (ρ.linHom ρ)).map_mem P,?_,?_⟩
  · intro x
    rw [symmetrize_apply,LinearMap.smul_apply,LinearMap.sum_apply]
    exact W.smul_mem _ (W.sum_mem fun g _ => hW g _ (Submodule.IsCompl.projection_apply_mem hu (ρ g⁻¹ x)))
  intro x hx
  have he (g : G) : ρ.linHom ρ g P x = x := by
    change ρ g (Submodule.IsCompl.projection hu (ρ g⁻¹ x)) = x
    rw [show Submodule.IsCompl.projection hu (ρ g⁻¹ x) = ρ g⁻¹ x from
      Submodule.IsCompl.projection_apply_left hu ⟨_,hW g⁻¹ x hx⟩,cancel_action]
  rw [symmetrize_apply,LinearMap.smul_apply,LinearMap.sum_apply]
  simp only [he,sum_const,card_univ,← Nat.cast_smul_eq_nsmul k,smul_smul,
    inv_mul_cancel₀ (show (Fintype.card G : k) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_smul]

end Septic.QuarticMotion
