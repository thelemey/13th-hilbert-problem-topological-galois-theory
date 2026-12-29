import Septic.HasseDot
import Septic.HasseCodes

/-! Записка 55. §5, (6). Точный сертификат PLU. Проверяются размер цифр, треугольность и все коэффициенты произведения после перестановки строк. -/
namespace Septic.HasseWitt
open Finset
variable {n : ℕ} {L U : ℕ → ℕ}
variable {H : ℕ → ℕ} {σ : ℕ}

def factorOK (L U : ℕ → ℕ) (i j : ℕ) :=
  let x := digit 5 (L i) j
  let y := digit 16 (U i) j
  decide (x ≤ 16 ∧ y ≤ 16 ∧ (i < j → x = 0) ∧ (j < i → y = 0) ∧ (i = j → x = 1))

def factors (n : ℕ) (L U : ℕ → ℕ) :=
  check (fun i => check (factorOK L U i) n) n

def multiplyOK (n : ℕ) (H L U : ℕ → ℕ) (σ : ℕ) :=
  check (fun i => check (fun j =>
    digit 16 (combine n L U i) j % 17 == digit 5 (H (digit 8 σ i)) j) n) n

def diagonal (U : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => diagonal U n * digit 16 (U n) n

theorem diagonal_eq (U : ℕ → ℕ) (n : ℕ) :
    diagonal U n = ∏ i : Fin n, digit 16 (U i.val) i.val := by
  rw [Fin.prod_univ_eq_prod_range (fun i => digit 16 (U i) i)]
  induction n with
  | zero => simp [diagonal]
  | succ n ih => rw [diagonal,ih,prod_range_succ]

theorem factors_spec (h : factors n L U = true) (i j : ℕ) (hi : i < n) (hj : j < n) :
    digit 5 (L i) j ≤ 16 ∧ digit 16 (U i) j ≤ 16 ∧ (i < j → digit 5 (L i) j = 0) ∧
      (j < i → digit 16 (U i) j = 0) ∧ (i = j → digit 5 (L i) j = 1) :=
  of_decide_eq_true ((check_iff _ _).mp ((check_iff _ _).mp h i hi) j hj)

theorem product_spec (hn : n ≤ 195) (h : factors n L U = true)
    (hc : multiplyOK n H L U σ = true) (i j : Fin n) :
    (∑ k : Fin n, digit 5 (L i.val) k.val * digit 16 (U k.val) j.val) % 17 =
      digit 5 (H (digit 8 σ i.val)) j.val := by
  rw [← combine_eq hn (fun a b ha hb => (factors_spec h a b ha hb).1)
    (fun a b ha hb => (factors_spec h a b ha hb).2.1)]
  exact eq_of_beq ((check_iff _ _).mp ((check_iff _ _).mp hc _ i.isLt) _ j.isLt)

end Septic.HasseWitt
