import Septic.CostProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Записка 60. §4. Равномерная численная оценка вклада высших степеней простых через телескопическую сумму. -/
namespace Septic.Cost
open Finset
open scoped Nat
variable {n p d : ℕ}

open Real

noncomputable def tail (j : ℕ) := (log (j-1 : ℝ) + 2) / ((j:ℝ)-1)

theorem tail_step (hp : 2 ≤ p) :
    log p / ((p:ℝ)*(p-1)) ≤ tail p - tail (p+1) := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hn : (0:ℝ) < p := by linarith
  have ht : (0:ℝ) < p-1 := by linarith
  have he := log_le_sub_one_of_pos (div_pos hn ht)
  rw [log_div hn.ne' ht.ne',le_sub_iff_add_le,le_div_iff₀ ht] at he
  have hu : log p - log (p-1) ≤ 1 := by
    have hg := log_le_sub_one_of_pos (div_pos hn ht)
    rw [log_div hn.ne' ht.ne'] at hg
    exact hg.trans (by rw [sub_le_iff_le_add,div_le_iff₀ ht];linarith)
  unfold tail
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  field_simp
  nlinarith

theorem prime_tail (n : ℕ) :
    ∑ p ∈ primes n, log p / ((p:ℝ)*(p-1)) ≤ 2 := by
  have hs : primes n ⊆ Ico 2 (n+2) := fun p h =>
    mem_Ico.mpr ⟨(mem_primes.mp h).2.two_le,by have := (mem_primes.mp h).1;omega⟩
  have hz (p : ℕ) (hp : 2 ≤ p) : 0 ≤ log p / ((p:ℝ)*(p-1)) := by
    have hh : (2:ℝ) ≤ p := by exact_mod_cast hp
    exact div_nonneg (log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => hz i (mem_Ico.mp hi).1)).trans ?_
  refine (sum_le_sum (fun i hi => tail_step (mem_Ico.mp hi).1)).trans ?_
  have he := sum_Ico_sub (fun i => -tail i) (by omega : 2 ≤ n+2)
  simp only [neg_sub_neg] at he
  rw [he]
  have h2 : tail 2 = 2 := by norm_num [tail]
  have hn : 0 ≤ tail (n+2) := by
    unfold tail
    push_cast
    exact div_nonneg (add_nonneg (log_nonneg (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]))
      (by norm_num)) (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
  linarith

end Septic.Cost
