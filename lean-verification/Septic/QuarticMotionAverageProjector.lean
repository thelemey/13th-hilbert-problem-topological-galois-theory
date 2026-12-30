import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Trace

/-! Записка 62. §6. След проектора на инварианты произвольного представления. -/
namespace Septic.QuarticMotion
open Finset Representation LinearMap Module
open scoped Classical TensorProduct
variable {k G V : Type} [Field k] [CharZero k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V}

def commonFixed (ρ : Representation k G V) : Submodule k V where
  carrier := {x | ∀ g, ρ g x = x}
  add_mem' := fun hx hy g => (map_add _ _ _).trans (congrArg₂ (· + ·) (hx g) (hy g))
  zero_mem' := fun g => map_zero (ρ g)
  smul_mem' := fun a _ hx g => (map_smul (ρ g) a _).trans (congrArg (a • ·) (hx g))

noncomputable def symmetrize (ρ : Representation k G V) : Module.End k V :=
  (Fintype.card G : k)⁻¹ • ∑ g, ρ g

omit [CharZero k] in
theorem symmetrize_apply (ρ : Representation k G V) (x : V) :
    symmetrize ρ x = (Fintype.card G : k)⁻¹ • ∑ g, ρ g x := by
  simp only [symmetrize,LinearMap.smul_apply,LinearMap.sum_apply]

theorem symmetrize_proj (ρ : Representation k G V) :
    IsProj (commonFixed ρ) (symmetrize ρ) := by
  constructor
  · intro x g
    rw [symmetrize_apply,map_smul,map_sum]
    simp only [← Module.End.mul_apply,← map_mul]
    exact congrArg ((Fintype.card G : k)⁻¹ • ·)
      (Equiv.sum_comp (Equiv.mulLeft g) (fun h => ρ h x))
  intro x hx
  have he : ∀ g, ρ g x = x := hx
  rw [symmetrize_apply]
  simp only [he,sum_const,card_univ,← Nat.cast_smul_eq_nsmul k,smul_smul,
    inv_mul_cancel₀ (show (Fintype.card G : k) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_smul]

theorem symmetrize_rank [FiniteDimensional k V] (ρ : Representation k G V) :
    (finrank k (commonFixed ρ) : k) =
      (Fintype.card G : k)⁻¹ * ∑ g, trace k _ (ρ g) := by
  rw [← (symmetrize_proj ρ).trace,symmetrize,map_smul,map_sum,smul_eq_mul]

end Septic.QuarticMotion
