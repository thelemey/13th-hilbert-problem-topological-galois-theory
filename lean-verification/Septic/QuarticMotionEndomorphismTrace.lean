import Septic.QuarticMotionAverageProjector

/-! Записка 62. §6. След сопряжения и размерность коммутанта. -/
namespace Septic.QuarticMotion
open Finset Representation LinearMap Module
open scoped Classical TensorProduct
variable {k G V : Type} [Field k] [CharZero k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V}

variable [FiniteDimensional k V]

omit [CharZero k] [Fintype G] in
theorem conjugation_trace (ρ : Representation k G V) (g : G) :
    trace k _ ((ρ.linHom ρ) g) = trace k _ (ρ g) * trace k _ (ρ g⁻¹) := by
  let e : (Dual k V ⊗[k] V) ≃ₗ[k] (V →ₗ[k] V) := dualTensorHomEquivOfBasis (finBasis k V)
  have he : e.conj (TensorProduct.map (ρ.dual g) (ρ g)) = (ρ.linHom ρ) g := by
    apply LinearMap.ext
    intro f
    obtain ⟨x,rfl⟩ := e.surjective f
    simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun (dualTensorHom_comm ρ ρ g) x
  rw [← he]
  have ht := trace_conj' (R:=k) (M:=Dual k V ⊗[k] V) (N:=V →ₗ[k] V)
    (TensorProduct.map (ρ.dual g) (ρ g)) e
  have hh := trace_tensorProduct' (ρ.dual g) (ρ g)
  rw [dual_apply,trace_transpose',mul_comm] at hh
  exact ht.trans hh

theorem commutant_rank (h : (∑ g, trace k _ (ρ g) * trace k _ (ρ g⁻¹)) =
    (Fintype.card G : k)) : finrank k (commonFixed (ρ.linHom ρ)) = 1 := by
  have he := symmetrize_rank (ρ.linHom ρ)
  simp only [conjugation_trace,h,inv_mul_cancel₀ (show (Fintype.card G : k) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at he
  exact_mod_cast he

end Septic.QuarticMotion
