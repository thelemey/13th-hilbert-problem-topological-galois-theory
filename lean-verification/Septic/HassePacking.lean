import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Positivity

/-! Записка 55. §5. Подстановка Кронекера для многочленов с натуральными коэффициентами. Доказательство извлечения любой цифры без переносов. -/
namespace Septic.HasseWitt
open Finset Polynomial
variable {B n : ℕ} {P : ℕ[X]}

def digit (width number index : ℕ) := (number >>> (width * index)) % (2^width)

theorem digit_eq (width number index : ℕ) :
    digit width number index = number / (2^width)^index % (2^width) := by
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul]

theorem split_eval (P : ℕ[X]) (B : ℕ) :
    P.eval B = B * (divX P).eval B + P.coeff 0 := by
  conv_lhs => rw [← X_mul_divX_add (p:=P),eval_add,eval_mul,eval_C,eval_X]

theorem digits_of_coeff_lt (hB : 0 < B) (h : ∀ i, P.coeff i < B) (n : ℕ) :
    P.eval B / B^n % B = P.coeff n := by
  induction n generalizing P with
  | zero =>
    rw [pow_zero,Nat.div_one,split_eval,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (h 0)]
  | succ n ih =>
    rw [pow_succ',← Nat.div_div_eq_div_mul,split_eval,Nat.mul_add_div hB,
      Nat.div_eq_of_lt (h 0),Nat.add_zero,ih (P:=divX P),coeff_divX]
    intro i
    rw [coeff_divX]
    exact h _

theorem digits_of_eval_lt (h : P.eval 1 < 2^B) (n : ℕ) :
    digit B (P.eval (2^B)) n = P.coeff n := by
  rw [digit_eq]
  refine digits_of_coeff_lt (by positivity) ?_ n
  intro i
  induction i generalizing P with
  | zero => rw [split_eval,one_mul] at h;omega
  | succ i ih =>
    rw [← coeff_divX]
    rw [split_eval,one_mul] at h
    exact ih (by omega)

end Septic.HasseWitt
