import Septic.HassePacking
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Записка 55. §5. Проверка матричного произведения целыми строками. При отсутствии переноса одна цифра произведения равна скалярному произведению. -/
namespace Septic.HasseWitt
open Finset
variable {n : ℕ} {L U : ℕ → ℕ}

def accumulate (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accumulate f n + f n

theorem accumulate_eq (f : ℕ → ℕ) (n : ℕ) :
    accumulate f n = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range f]
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate,ih,sum_range_succ]

theorem dot_split (a b : Fin n → ℕ) (B : ℕ) :
    (∑ i, a i * b i) =
      (∑ i, a i * (b i % B)) + B * ∑ i, a i * (b i / B) := by
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  calc
    _ = a i * (b i % B + B*(b i / B)) := by rw [Nat.mod_add_div]
    _ = _ := by ring

theorem dot_digit {B : ℕ} (hB : 0 < B) (a b : Fin n → ℕ) (j : ℕ)
    (h : ∀ l ≤ j, ∑ i, a i * (b i / B^l % B) < B) :
    (∑ i, a i * b i) / B^j % B = ∑ i, a i * (b i / B^j % B) := by
  induction j generalizing b with
  | zero =>
    simp only [pow_zero,Nat.div_one] at h ⊢
    rw [dot_split a b B,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by simpa using h 0 le_rfl)]
  | succ j ih =>
    have hl : ∑ i, a i * (b i % B) < B := by simpa using h 0 (Nat.zero_le _)
    rw [pow_succ',← Nat.div_div_eq_div_mul,dot_split a b B,Nat.add_mul_div_left _ _ hB,
      Nat.div_eq_of_lt hl,zero_add,ih (b:=fun i => b i/B)]
    · simp only [Nat.div_div_eq_div_mul]
    intro l hh
    simpa only [Nat.div_div_eq_div_mul,pow_succ'] using h (l+1) (Nat.succ_le_succ hh)

def combine (n : ℕ) (L U : ℕ → ℕ) (i : ℕ) :=
  accumulate (fun k => digit 5 (L i) k * U k) n

theorem combine_eq (hn : n ≤ 195)
    (hl : ∀ i j, i < n → j < n → digit 5 (L i) j ≤ 16)
    (hu : ∀ i j, i < n → j < n → digit 16 (U i) j ≤ 16)
    (i j : Fin n) : digit 16 (combine n L U i.val) j.val =
      ∑ k : Fin n, digit 5 (L i.val) k.val * digit 16 (U k.val) j.val := by
  rw [digit_eq,combine,accumulate_eq]
  simp only [digit_eq 16]
  apply dot_digit (by decide) (fun k : Fin n => digit 5 (L i.val) k.val)
    (fun k => U k.val)
  intro l hj
  calc
    _ ≤ ∑ _k : Fin n, (16:ℕ)*16 := sum_le_sum fun k _ => Nat.mul_le_mul
      (hl _ _ i.isLt k.isLt) (by rw [← digit_eq];exact hu _ _ k.isLt (hj.trans_lt j.isLt))
    _ < _ := by simp;omega

end Septic.HasseWitt
