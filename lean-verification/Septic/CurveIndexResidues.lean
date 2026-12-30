import Mathlib.Tactic.NormNum

/-! Записка 04. §6. Целые коэффициенты дивизора в оставшихся строках. -/
namespace Septic.CurveIndex
variable {a b c : ℤ}

theorem row257 (h : (2520:ℤ) ∣ 72 - (1260*a + 504*b + 360*c)) :
    a % 2 = 0 ∧ b % 5 = 3 ∧ c % 7 = 3 := by omega

theorem row345 (h : (2520:ℤ) ∣ 84 - (840*a + 630*b + 504*c)) :
    a % 3 = 1 ∧ b % 4 = 2 ∧ c % 5 = 1 := by omega

theorem row356 (h : (2520:ℤ) ∣ 84 - (840*a + 504*b + 420*c)) :
    b % 5 = 1 ∧ ((a % 3 = 0 ∧ c % 6 = 5) ∨ (a % 3 = 1 ∧ c % 6 = 3) ∨
      (a % 3 = 2 ∧ c % 6 = 1)) := by
  obtain ⟨q,hq⟩ := h
  have hh : (6:ℤ) ∣ 2*a + c - 5 := by
    have hb : b % 5 = 1 := by omega
    exact ⟨-q - (b/5) - 1,by omega⟩
  have : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases this with h'|h'|h' <;> omega

end Septic.CurveIndex
