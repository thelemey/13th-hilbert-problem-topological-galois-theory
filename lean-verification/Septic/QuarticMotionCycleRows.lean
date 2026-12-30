import Mathlib.Data.List.Nodup
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Factorial.Basic

/-! Записка 62. §6. Все векторы кратностей циклов разбиений семёрки. -/
namespace Septic.QuarticMotion


abbrev CycleRow := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def cycleRows : List CycleRow :=
  [(7,0,0,0,0,0,0),
   (5,1,0,0,0,0,0),
   (3,2,0,0,0,0,0),
   (1,3,0,0,0,0,0),
   (4,0,1,0,0,0,0),
   (2,1,1,0,0,0,0),
   (0,2,1,0,0,0,0),
   (1,0,2,0,0,0,0),
   (3,0,0,1,0,0,0),
   (1,1,0,1,0,0,0),
   (0,0,1,1,0,0,0),
   (2,0,0,0,1,0,0),
   (0,1,0,0,1,0,0),
   (1,0,0,0,0,1,0),
   (0,0,0,0,0,0,1)]

def totalSize (m : CycleRow) : ℕ :=
  let (a,b,c,d,e,f,g) := m
  a + 2*b + 3*c + 4*d + 5*e + 6*f + 7*g

def centralWeight (m : CycleRow) : ℕ :=
  let (a,b,c,d,e,f,g) := m
  1^a * Nat.factorial a *
    2^b * Nat.factorial b *
    3^c * Nat.factorial c *
    4^d * Nat.factorial d *
    5^e * Nat.factorial e *
    6^f * Nat.factorial f *
    7^g * Nat.factorial g

theorem distinct_rows : cycleRows.Nodup := by
  simp [cycleRows,List.nodup_cons]

set_option maxHeartbeats 1500000 in
theorem cycle_rows_iff (m : CycleRow) : m ∈ cycleRows ↔ totalSize m = 7 := by
  constructor
  · exact (show ∀ x ∈ cycleRows, totalSize x = 7 by decide) m
  rcases m with ⟨a,b,c,d,e,f,g⟩
  intro h
  change a + 2*b + 3*c + 4*d + 5*e + 6*f + 7*g = 7 at h
  have hg : g ≤ 1 := by omega
  interval_cases g
  · have hf : f ≤ 1 := by omega
    interval_cases f
    · have he : e ≤ 1 := by omega
      interval_cases e
      · have hd : d ≤ 1 := by omega
        interval_cases d
        · have hc : c ≤ 2 := by omega
          interval_cases c
          · have hb : b ≤ 3 := by omega
            interval_cases b
            · have ha : a = 7 := by omega
              subst a
              decide
            · have ha : a = 5 := by omega
              subst a
              decide
            · have ha : a = 3 := by omega
              subst a
              decide
            · have ha : a = 1 := by omega
              subst a
              decide
          · have hb : b ≤ 2 := by omega
            interval_cases b
            · have ha : a = 4 := by omega
              subst a
              decide
            · have ha : a = 2 := by omega
              subst a
              decide
            · have ha : a = 0 := by omega
              subst a
              decide
          · have hb : b = 0 := by omega
            subst b
            have ha : a = 1 := by omega
            subst a
            decide
        · have hc : c ≤ 1 := by omega
          interval_cases c
          · have hb : b ≤ 1 := by omega
            interval_cases b
            · have ha : a = 3 := by omega
              subst a
              decide
            · have ha : a = 1 := by omega
              subst a
              decide
          · have hb : b = 0 := by omega
            subst b
            have ha : a = 0 := by omega
            subst a
            decide
      · have hd : d = 0 := by omega
        subst d
        have hc : c = 0 := by omega
        subst c
        have hb : b ≤ 1 := by omega
        interval_cases b
        · have ha : a = 2 := by omega
          subst a
          decide
        · have ha : a = 0 := by omega
          subst a
          decide
    · have he : e = 0 := by omega
      subst e
      have hd : d = 0 := by omega
      subst d
      have hc : c = 0 := by omega
      subst c
      have hb : b = 0 := by omega
      subst b
      have ha : a = 1 := by omega
      subst a
      decide
  · have hf : f = 0 := by omega
    subst f
    have he : e = 0 := by omega
    subst e
    have hd : d = 0 := by omega
    subst d
    have hc : c = 0 := by omega
    subst c
    have hb : b = 0 := by omega
    subst b
    have ha : a = 0 := by omega
    subst a
    decide

end Septic.QuarticMotion
