import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Записка 61, §3. Независимая вариация коэффициентов f и P.
Параметр u означает скорость корня x, v — скорость корня производной P. -/
namespace Septic.TangentExample
noncomputable section
open Polynomial
variable {M : Type} [Field M] [CharZero M]

def f (a b c : M) : M[X] := X^7 + C a*X^3 + C b*X^2 + C c*X + 1
def R (q : M[X]) : M[X] := X * derivative q - 7*q
def S (a b c w : M) : M[X] :=
  -4*C a*(X^2+C w*X+C w^2) - 5*C b*(X+C w) - 6*C c
def P (w : M) : M[X] := C (2 : M)⁻¹ * X^2 - C w*X

omit [CharZero M] in
theorem critical (a b c : M) :
    R (f a b c) = -4*C a*X^3-5*C b*X^2-6*C c*X-7 := by
  simp [R,f,derivative_pow,map_ofNat]
  ring

omit [CharZero M] in
theorem factor {a b c w : M} (h : eval w (R (f a b c)) = 0) :
    R (f a b c) = (X-C w)*S a b c w := by
  have hc := congrArg (C : M →+* M[X]) h
  rw [critical] at hc ⊢
  simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_neg,eval_ofNat,
    map_sub,map_mul,map_pow,map_neg,map_ofNat,map_zero] at hc
  unfold S
  linear_combination hc

theorem derivative_P (w : M) : derivative (P w) = X-C w := by
  have hh : C (2 : M)⁻¹ * 2 = (1 : M[X]) := by
    rw [← map_ofNat (C : M →+* M[X]) 2,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  simp [P,derivative_pow,map_ofNat]
  linear_combination X * hh

omit [CharZero M] in
theorem allowed (a b c w : M) :
    (X * S a b c w).natDegree ≤ 3 ∧ eval 0 (X * S a b c w) = 0 := by
  constructor
  · unfold S
    compute_degree!
  · simp

theorem common_root (w : M) :
    eval w (derivative (P w)) = 0 ∧ derivative (derivative (P w)) = 1 := by
  simp [derivative_P]

theorem nonzero_direction {a b c w : M} (h : eval w (R (f a b c)) = 0) :
    X*S a b c w ≠ 0 := by
  intro hn
  have he := factor h
  rw [(mul_eq_zero.mp hn).resolve_left X_ne_zero,mul_zero] at he
  have ht := congrArg (eval 0) he
  norm_num [R,f] at ht

theorem kernel {a b c w : M} (h : eval w (R (f a b c)) = 0) :
    R (f a b c)*X^2 - X*(X*S a b c w)*derivative (P w) = 0 := by
  rw [factor h,derivative_P]
  ring

theorem stationary {a b c w x u : M} (h : eval w (R (f a b c)) = 0)
    (hx : eval x (f a b c) = 0) (hs : eval x (derivative (f a b c)) ≠ 0)
    (hu : eval x (X*S a b c w) + eval x (derivative (f a b c))*u = 0) :
    eval x (X^2) + eval x (derivative (P w))*u = 0 := by
  have hn : x ≠ 0 := by
    rintro rfl
    simp [f] at hx
  have he := congrArg (eval x) (kernel h)
  simp only [R,eval_sub,eval_mul,eval_X,hx,mul_zero,sub_zero,eval_zero] at he
  rw [eval_mul,eval_X] at hu
  apply (mul_eq_zero.mp (show x * eval x (derivative (f a b c)) *
      (eval x (X^2) + eval x (derivative (P w))*u) = 0 from by
    linear_combination he + x * eval x (derivative (P w)) * hu)).resolve_left (mul_ne_zero hn hs)

omit [CharZero M] in
theorem speed (w v : M) :
    eval w (derivative (X^2)) + v = 0 ↔ v = -2*w := by
  simp [derivative_pow,neg_mul]
  constructor <;> intro h <;> linear_combination h

omit [CharZero M] in
theorem obstruction {a b c w : M} (h : eval w (R (f a b c)) = 0) :
    eval w (R (X*S a b c w)) + eval w (derivative (R (f a b c)))*(-2*w) =
      w^2*eval w (derivative (S a b c w))-8*w*eval w (S a b c w) := by
  rw [factor h]
  simp [R,derivative_mul]
  ring

omit [CharZero M] in
theorem expanded (a b c w : M) :
    w^2*eval w (derivative (S a b c w))-8*w*eval w (S a b c w) =
      84*a*w^3 + 75*b*w^2 + 48*c*w := by
  simp [S,derivative_pow]
  ring

end
end Septic.TangentExample
