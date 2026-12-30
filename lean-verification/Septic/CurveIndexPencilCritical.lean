import Septic.CurveIndexTrinomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Записка 04. §4. Единственная ненулевая конечная критическая точка нормированного пучка. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}

def criticalMark (j : ℕ) (M : Type) [Field M] : M :=
  if j = 1 then -7/6 else -7/5

def criticalParameter (j : ℕ) (M : Type) [Field M] : M :=
  if j = 1 then 7^7/6^6 else -(7^7)/(5^5 * 4)

theorem OnPencil.derivative (h : OnPencil j s x) (hj : j = 1 ∨ j = 2) :
    (x+1) * (derivative (pencil j s)).eval x =
      x^6 * ((7-(j:M))*x+7) := by
  unfold OnPencil at h
  rcases hj with rfl|rfl <;>
    norm_num [pencil,derivative_mul,derivative_pow] <;> first | linear_combination h | linear_combination 2*h

variable [CharZero M]

theorem critical_data (hj : j = 1 ∨ j = 2) (M : Type) [Field M] [CharZero M] :
    let a := criticalMark j M
    let s := criticalParameter j M
    s ≠ 0 ∧ OnPencil j s a ∧
    (pencil j s).derivative.eval a = 0 ∧ (pencil j s).derivative.derivative.eval a ≠ 0 := by
  rcases hj with rfl|rfl <;>
    norm_num [criticalMark,criticalParameter,OnPencil,pencil,derivative_mul,derivative_pow]

theorem OnPencil.critical (h : OnPencil j s x) (hj : j = 1 ∨ j = 2) (hs : s ≠ 0)
    (hd : (pencil j s).derivative.eval x = 0) : x = criticalMark j M := by
  have he := (h.derivative hj).symm
  rw [hd,mul_zero] at he
  have hh := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (h.nonzero hs))
  rcases hj with rfl|rfl <;> norm_num [criticalMark] at hh ⊢
  · linear_combination hh/6
  · linear_combination hh/5

end Septic.CurveIndex
