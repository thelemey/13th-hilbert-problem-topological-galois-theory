import Septic.CostProduct
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Записка 60. §4. Отделение первых степеней простых в формуле Лежандра и оценка остатка. -/
namespace Septic.Cost
open Finset
open scoped Nat
variable {n p d : ℕ}

theorem factorial_product (n : ℕ) :
    n ! = ∏ p ∈ primes n, p ^ (n !).factorization p := by
  have he : primes n = (n !).primeFactors := by
    ext p
    rw [mem_primes,Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.2,h.2.dvd_factorial.mpr h.1,Nat.factorial_ne_zero _⟩,
      fun h => ⟨h.1.dvd_factorial.mp h.2.1,h.1⟩⟩
  rw [he]
  exact (Nat.factorization_prod_pow_eq_self (Nat.factorial_ne_zero n)).symm

theorem legendre_step (hp : p.Prime) (n : ℕ) :
    (n !).factorization p = n/p + ((n/p)!).factorization p := by
  let b := Nat.log p n + 1
  have hb : Nat.log p n < b := Nat.lt_succ_self _
  have ht : Nat.log p (n/p) < b := (Nat.log_mono_right (Nat.div_le_self _ _)).trans_lt hb
  rw [Nat.factorization_factorial hp (hb.trans (Nat.lt_succ_self b)),
    Nat.factorization_factorial hp ht,sum_eq_sum_Ico_succ_bot (by omega : 1 < b+1),pow_one,
    ← sum_Ico_add (fun i => n / p ^ i) 1 b 1]
  simp only [pow_add,pow_one,Nat.div_div_eq_div_mul,mul_comm p]

theorem legendre_gap (hp : p.Prime) (n d : ℕ) :
    (n/p-d : ℕ) ≤ (n !).factorization p ∧
    (((n !).factorization p : ℝ) - ((n/p-d : ℕ) : ℝ)) ≤
      (n:ℝ) / ((p:ℝ) * (p-1)) + d := by
  rw [legendre_step hp]
  constructor
  · exact (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
  have ht : (((n/p)!).factorization p : ℝ) ≤ (n:ℝ) / ((p:ℝ) * (p-1)) := by
    refine le_trans (Nat.cast_le.mpr (Nat.factorization_factorial_le_div_pred hp (n/p))) ?_
    rw [Nat.div_div_eq_div_mul]
    have hh := Nat.cast_div_le (α:=ℝ) (m:=n) (n:=p*(p-1))
    rwa [Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one] at hh
  have hd : ((n/p:ℕ) : ℝ) ≤ ((n/p-d:ℕ):ℝ) + d := by exact_mod_cast (show (n/p:ℕ) ≤ n/p-d+d from le_tsub_add)
  rw [Nat.cast_add]
  linarith

end Septic.Cost
