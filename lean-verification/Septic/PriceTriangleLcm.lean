import Septic.PriceGenusRange
import Mathlib.Tactic.IntervalCases

/-! Записка 58. §§7–8. Верхняя граница НОК для троек и четвёрок с малым дефектом. -/
namespace Septic.Price
variable {b c a i j n g₀ g m : ℕ} {es : List ℕ}

theorem triangle_lcm (ha : 2 ≤ a) (hai : a ≤ i) (hij : i ≤ j) (hj : j ≤ 12)
    (he : 41*b < 42*(b/a + b/i + b/j)) : joinOrders [a,i,j] ≤ 30 := by
  have ha' : b/a ≤ b/2 := Nat.div_le_div_left ha (by decide)
  by_cases h : a = 2
  · subst a
    by_cases h : i = 2
    · subst i
      interval_cases j <;> decide
    have hu : b/i ≤ b/3 := Nat.div_le_div_left (by omega) (by decide)
    by_cases h : i = 3
    · subst i
      have hh : j ≤ 6 := by
        by_contra! hh
        have hv : b/j ≤ b/7 := Nat.div_le_div_left hh (by decide)
        omega
      interval_cases j <;> decide
    have hv : b/i ≤ b/4 := Nat.div_le_div_left (by omega) (by decide)
    have hh : j ≤ 4 := by
      by_contra! hh
      have hw : b/j ≤ b/5 := Nat.div_le_div_left hh (by decide)
      omega
    rw [show i = 4 by omega,show j = 4 by omega]
    decide
  have hu : b/a ≤ b/3 := Nat.div_le_div_left (by omega) (by decide)
  have hv : b/i ≤ b/3 := Nat.div_le_div_left (by omega) (by decide)
  have hh : j ≤ 3 := by
    by_contra! hh
    have hw : b/j ≤ b/4 := Nat.div_le_div_left hh (by decide)
    omega
  rw [show a = 3 by omega,show i = 3 by omega,show j = 3 by omega]
  decide

theorem quad_lcm (ha : 2 ≤ a) (hai : a ≤ i) (hij : i ≤ j) (hjn : j ≤ n)
    (he : 83*b < 42*(b/a + b/i + b/j + b/n)) : joinOrders [a,i,j,n] ≤ 30 := by
  have hx : b/a ≤ b/2 := Nat.div_le_div_left ha (by decide)
  have hu : b/i ≤ b/2 := Nat.div_le_div_left (by omega) (by decide)
  have hv : b/j ≤ b/2 := Nat.div_le_div_left (by omega) (by decide)
  have hh : n ≤ 2 := by
    by_contra! hh
    have hw : b/n ≤ b/3 := Nat.div_le_div_left hh (by decide)
    omega
  rw [show a = 2 by omega,show i = 2 by omega,show j = 2 by omega,show n = 2 by omega]
  decide

end Septic.Price
