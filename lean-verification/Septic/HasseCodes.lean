import Septic.HasseMinors

/-! Записка 55. §5. Чтение строки и столбца формулы (5). Нижние двенадцать бит хранят подмножество, остальные — показатель. -/
namespace Septic.HasseWitt
open Finset
variable {n : ℕ}

def check (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => check p n && p n

theorem check_iff (p : ℕ → Bool) (n : ℕ) :
    check p n = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero => simp [check]
  | succ n ih =>
    rw [check,Bool.and_eq_true,ih]
    exact ⟨fun ⟨hh,h⟩ i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
      (hh i) (fun he => he.symm ▸ h),fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩⟩

def subsetCode (index : ℕ) := index % 4096

def level (index : ℕ) := index >>> 12

def exponent (row col : ℕ) := 17 * level col - level row

def number (four : Bool) (row col : ℕ) : ℕ :=
  if level row ≤ 17 * level col then
    minorCoeff four (subsetCode row) (subsetCode col) (exponent row col)
  else 0

def safe (four : Bool) (row col : ℕ) :=
  decide (minor four (1:ℕ) (subsetCode row) (subsetCode col) < 2^512)

def codeAt (data i : ℕ) := digit 17 data i

def noCarry (four : Bool) (data n : ℕ) :=
  check (fun i => check (fun j => safe four (codeAt data i) (codeAt data j)) n) n

theorem noCarry_bound {four : Bool} {data : ℕ} (h : noCarry four data n = true)
    (i j : Fin n) : minor four (1:ℕ) (subsetCode (codeAt data i.val))
      (subsetCode (codeAt data j.val)) < 2^512 := by
  unfold noCarry at h
  have hh := (check_iff _ _).mp ((check_iff _ _).mp h _ i.isLt) _ j.isLt
  exact of_decide_eq_true hh

end Septic.HasseWitt
