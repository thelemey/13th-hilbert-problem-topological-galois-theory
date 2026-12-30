import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Записка 58. §8. Монотонность границы Кастельнуово и формула через частное с остатком. -/
namespace Septic.Price
open Finset
variable {b h r g g₀ d t : ℕ}

/-- Удвоенная правая часть в неравенстве Кастельнуово. -/
def castel (h r : ℕ) := 2 * ∑ i ∈ range h, (h - 1 - (i+1)*(r-1))

theorem castel_anti (h : ℕ) {r s : ℕ} (hrs : r ≤ s) : castel h s ≤ castel h r := by
  apply Nat.mul_le_mul_left
  exact sum_le_sum fun i _ =>
    Nat.sub_le_sub_left (Nat.mul_le_mul_left (i+1) (Nat.sub_le_sub_right hrs 1)) _

theorem series_total (d u v : ℕ) :
    2 * ∑ i ∈ range u, (u*d + v - (i+1)*d) = u*(u-1)*d + 2*u*v := by
  induction u generalizing v with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ,Nat.add_sub_cancel_left,mul_add]
    have he : (u+1)*d + v = u*d + (d+v) := by ring
    rw [he,ih (d+v)]
    cases u <;> simp only [Nat.add_sub_cancel,Nat.zero_sub] <;> ring

def castelFormula (h r : ℕ) :=
  let u := (h-1)/(r-1)
  let v := (h-1)%(r-1)
  u*(u-1)*(r-1) + 2*u*v

theorem castel_formula (h : ℕ) (hr : 2 ≤ r) : castel h r = castelFormula h r := by
  let d := r-1
  let u := (h-1)/d
  let v := (h-1)%d
  have hd : 0 < d := by unfold d;omega
  have he : u*d + v = h-1 := by rw [mul_comm];exact Nat.div_add_mod _ _
  have hv : v < d := Nat.mod_lt _ hd
  have hu : u ≤ h := (Nat.div_le_self _ _).trans (Nat.sub_le h 1)
  have hs : ∑ i ∈ range u, (h-1-(i+1)*d) = ∑ i ∈ range h, (h-1-(i+1)*d) := by
    apply sum_subset (range_mono hu)
    intro i _ hi
    have hl := Nat.mul_le_mul_right d (Nat.succ_le_succ (le_of_not_gt (mt mem_range.mpr hi)))
    rw [Nat.succ_mul] at hl
    change u*d+d ≤ (i+1)*d at hl
    exact Nat.sub_eq_zero_of_le (le_trans (by omega) hl)
  change 2 * ∑ i ∈ range h, (h-1-(i+1)*d) = u*(u-1)*d+2*u*v
  rw [← hs,← he,series_total]

end Septic.Price
