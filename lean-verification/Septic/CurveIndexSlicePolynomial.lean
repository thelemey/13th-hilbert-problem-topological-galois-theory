import Septic.CurveIndexTrinomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Записка 04. §4. Ограничение трёхчленного семейства на прямую u = 1. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}

def sliceValue (j : ℕ) (x : M) := x^7 + x^j
noncomputable def slicePoly (j : ℕ) (s : M) : M[X] := X^7 + X^j - C s

theorem slice_eval (j : ℕ) (s x : M) : (slicePoly j s).eval x = sliceValue j x - s := by
  simp [slicePoly,sliceValue]

theorem slice_root : (slicePoly j s).IsRoot x ↔ sliceValue j x = s := by
  rw [IsRoot,slice_eval,sub_eq_zero]

theorem slice_map {N : Type} [Field N] (f : M →+* N) (j : ℕ) (s : M) :
    (slicePoly j s).map f = slicePoly j (f s) := by simp [slicePoly]

theorem slice_degree (hj : j < 7) (s : M) : (slicePoly j s).natDegree = 7 := by
  rw [slicePoly,natDegree_sub_C,natDegree_add_eq_left_of_natDegree_lt
    (by rw [natDegree_X_pow,natDegree_X_pow];exact hj),natDegree_X_pow]

theorem slice_monic (hj : j < 7) (s : M) : (slicePoly j s).Monic := by
  rw [Monic,leadingCoeff,slice_degree hj]
  simp [slicePoly,coeff_X_pow,show 7 ≠ j by omega]

theorem slice_derivative (hj : j = 1 ∨ j = 2) (s x : M) :
    (slicePoly j s).derivative.eval x = x^(j-1) * (7*x^(7-j)+(j:M)) := by
  rcases hj with rfl|rfl <;> norm_num [slicePoly,derivative_pow]
  ring

def Critical (j : ℕ) (x : M) := 7*x^(7-j) = -(j:M)

theorem slice_critical (hj : j = 1 ∨ j = 2) :
    (slicePoly j s).derivative.eval x = 0 ↔ (x = 0 ∧ j = 2) ∨ Critical j x := by
  rw [slice_derivative hj,mul_eq_zero,Critical,← eq_neg_iff_add_eq_zero]
  rcases hj with rfl|rfl <;> norm_num

theorem Critical.value (h : Critical j x) (hj : j = 1 ∨ j = 2) :
    7 * sliceValue j x = (7-(j:M))*x^j := by
  unfold Critical at h
  rw [sliceValue,show (7:ℕ) = 7-j+j from (Nat.sub_add_cancel (by omega)).symm,
    pow_add, mul_add,← mul_assoc,h]
  ring

end Septic.CurveIndex
