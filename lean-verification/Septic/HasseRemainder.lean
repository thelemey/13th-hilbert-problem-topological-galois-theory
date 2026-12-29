import Septic.HassePowers
import Septic.HasseIrreducible
import Septic.FrobeniusCritical
import Mathlib.Algebra.BigOperators.Fin

/-! Записка 55. §5. Рекурсия представляет степени во всех семи корнях и даёт требуемую матрицу после отбрасывания констант. -/
namespace Septic.HasseWitt
open Finset Polynomial
variable {k : Type} [Field k] [CharP k 17] {t x : k}

open Frobenius

theorem sixteen (k : Type) [Field k] [CharP k 17] : (16:k) = -1 := by
  linear_combination seventeen_eq_zero k

theorem eval_step (hx : f t t (t^6) x = 0) (q : Seven k) :
    (q.step t).eval x = q.eval x * x := by
  unfold Seven.step Seven.eval
  dsimp only
  rw [sixteen]
  unfold f at hx
  linear_combination -q.g * hx

theorem eval_power (hx : f t t (t^6) x = 0) (n : ℕ) : (powers t n).eval x = x^n := by
  induction n with
  | zero => simp [powers,Seven.eval]
  | succ n ih => rw [powers,eval_step hx,ih,pow_succ]

theorem power_expansion (hx : f t t (t^6) x = 0) (i : ℕ) :
    x^(17*i) = entry t 0 i + ∑ j : Fin 6, entry t (j.val+1) i * x^(j.val+1) := by
  rw [← eval_power hx]
  simp [Fin.sum_univ_succ,entry,Seven.eval,Seven.get]
  ring

theorem power_difference {y : k} (hx : f t t (t^6) x = 0) (hy : f t t (t^6) y = 0) (i : ℕ) :
    (x^i-y^i)^17 = ∑ j : Fin 6, entry t (j.val+1) i * (x^(j.val+1) - y^(j.val+1)) := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  rw [sub_pow_char,← pow_mul,← pow_mul,mul_comm i,power_expansion hx,power_expansion hy,
    add_sub_add_left_eq_sub]
  simp only [mul_sub,sum_sub_distrib]

end Septic.HasseWitt
