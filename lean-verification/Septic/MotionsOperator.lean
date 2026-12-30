import Septic.MotionsCoefficient
import Septic.MotionsFraction

/-! Записка 61. §3. Полиномиальный оператор R D − X (D f) ∂ и инвариантность f/Xⁿ. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}

noncomputable def critical (n : ℕ) (f : M[X]) := X * derivative f - C (n : M) * f

noncomputable def flow (D : Derivation k M M) (n : ℕ) (f : M[X]) : M[X] →+ M[X] where
  toFun P := critical n f * diff D P - X * diff D f * derivative P
  map_zero' := by simp
  map_add' P Q := by simp only [map_add];ring

theorem flow_apply (D : Derivation k M M) (n : ℕ) (f P : M[X]) :
    flow D n f P = critical n f * diff D P - X * diff D f * derivative P := rfl

theorem flow_leibniz (D : Derivation k M M) (n : ℕ) (f : M[X]) :
    Leibniz (flow D n f) := by
  intro P Q
  rw [flow_apply,flow_apply,flow_apply,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    derivative_mul]
  ring

theorem flow_constants (D : Derivation k M M) (n : ℕ) (f : M[X]) :
    OnConstants (flow D n f) (critical n f) := by
  intro c
  exact ⟨D c,by rw [flow_apply,derivative_C,diff_C,mul_zero,sub_zero]⟩

theorem flow_X (D : Derivation k M M) (n : ℕ) (f : M[X]) :
    flow D n f X = -(X * diff D f) := by
  simp [flow_apply]

theorem flow_input (D : Derivation k M M) (n : ℕ) (f : M[X]) :
    flow D n f f = -(C (n : M) * diff D f) * f := by
  rw [flow_apply,critical]
  ring

theorem flow_denominator (D : Derivation k M M) (n : ℕ) (f : M[X]) :
    flow D n f (X^n) = -(C (n : M) * diff D f) * X^n := by
  rw [flow_apply,diff_X_pow,derivative_X_pow,mul_zero,zero_sub]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

theorem first_invariant {Ω : Type} [Field Ω] [Algebra M Ω] {z : Ω} (hz : z ≠ 0)
    (D : Derivation k M M) (n : ℕ) (f : M[X]) :
    Presented (flow D n f) (critical n f) z (aeval z f / z^n) := by
  have he := Stable.eigen (flow_input D n f) (flow_denominator D n f) (critical n f)
  refine ⟨_,_,he,f,by simp,X^n,by simp,?_,?_⟩
  · rw [map_pow,aeval_X]; exact pow_ne_zero n hz
  rw [map_pow,aeval_X,div_mul_cancel₀ _ (pow_ne_zero n hz)]

end Septic.Motions
