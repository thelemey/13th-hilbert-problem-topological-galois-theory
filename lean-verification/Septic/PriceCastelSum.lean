import Septic.PriceCastel

/-! Записка 58. §8. Суммирование оценок для приращений функции Гильберта. -/
namespace Septic.Price
open Finset
variable {h r g : ℕ}

theorem power_sum (d : ℕ → ℕ) (h₀ : 1 ≤ d 0)
    (hs : ∀ i, d i + min h ((i+1)*(r-1)+1) ≤ d (i+1)) (n : ℕ) :
    n*h + 1 ≤ d n + ∑ i ∈ range n, (h-1-(i+1)*(r-1)) := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    rw [sum_range_succ,Nat.succ_mul]
    have := hs n
    omega

theorem castel_sum (d : ℕ → ℕ) (hr : 2 ≤ r) (h₀ : 1 ≤ d 0)
    (hs : ∀ i, d i + min h ((i+1)*(r-1)+1) ≤ d (i+1))
    (hu : ∃ n, d n + g ≤ n*h+1) : 2*g ≤ castelFormula h r := by
  obtain ⟨n,hn⟩ := hu
  have hp := power_sum d h₀ hs n
  have hm : (∑ i ∈ range n, (h-1-(i+1)*(r-1))) ≤ ∑ i ∈ range h, (h-1-(i+1)*(r-1)) := by
    rcases le_total n h with hl|hl
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hl) (fun _ _ _ => Nat.zero_le _)
    apply le_of_eq
    symm
    apply sum_subset (range_mono hl)
    intro i _ hi
    have := Nat.le_of_not_gt (mt mem_range.mpr hi)
    have := Nat.le_mul_of_pos_right (i+1) (show 0 < r-1 by omega)
    omega
  rw [← castel_formula _ hr,castel]
  omega

end Septic.Price
