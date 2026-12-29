import Septic.AffineLineAction
import Septic.SevenNormalizer
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Записка 50. Четыре собственных вектора с различными весами при сопряжении семицикла в квадрат. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}

variable {σ τ : M ≃ₐ[F] M} {a : F}

theorem weight_seven (hs : σ^7 = 1) (hx : x ≠ 0) (he : σ x = algebraMap F M a*x)
    (ha : a ≠ 1) : orderOf a = 7 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply orderOf_eq_prime _ ha
  have hh (n : ℕ) : (σ^n) x = algebraMap F M (a^n)*x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      change (σ^n) (σ x) = _
      rw [he,map_mul,AlgEquiv.commutes,ih,pow_succ',map_mul,mul_assoc]
  have hb := hh 7
  rw [hs] at hb
  apply (algebraMap F M).injective
  apply mul_right_cancel₀ hx
  rw [map_one,one_mul]
  exact hb.symm

theorem four_weights (hs : σ^7 = 1) (hr : τ*σ = σ^2*τ) (hx : x ≠ 0)
    (he : σ x = algebraMap F M a*x) (ha : a ≠ 1) :
    LinearIndependent F ![(1:M),τ x,x,x*τ x] := by
  have ho := weight_seven hs hx he ha
  let f : Module.End F M := (σ^2).toLinearEquiv.toLinearMap
  have hi : Function.Injective (fun i : Fin 4 => a^i.val) := by
    intro i j hij
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := a) _ _ hij
    · change i.val < orderOf a
      omega
    · change j.val < orderOf a
      omega
  have hu : f x = algebraMap F M (a^2)*x := by
    change (σ^2) x = _
    rw [sq]
    change σ (σ x) = _
    rw [he,map_mul,AlgEquiv.commutes,he,map_pow,sq,mul_assoc]
  have hv : f (τ x) = algebraMap F M a * τ x := by
    change (σ^2*τ) x = _
    rw [← hr]
    change τ (σ x) = _
    rw [he,map_mul,AlgEquiv.commutes]
  have hw : f (x*τ x) = algebraMap F M (a^3)*(x*τ x) := by
    rw [show f (x*τ x) = f x * f (τ x) from map_mul (σ^2) _ _,hu,hv,map_pow,map_pow]
    ring
  have hz : τ x ≠ 0 := (map_ne_zero τ).mpr hx
  apply f.eigenvectors_linearIndependent' _ hi
  intro i
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff,Algebra.smul_def]
  fin_cases i
  · exact ⟨by simpa using (show f 1 = 1 from map_one (σ^2)),one_ne_zero⟩
  · exact ⟨by simpa using hv,hz⟩
  · exact ⟨hu,hx⟩
  · exact ⟨hw,mul_ne_zero hx hz⟩

end Septic.Descent
