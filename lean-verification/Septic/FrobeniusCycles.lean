import Septic.FrobeniusPowers
import Septic.FrobeniusBurnside

/-! Записка 54. §4. Таблица циклов на парах для произвольных чётных перестановок нужных порядков. -/
namespace Septic.Frobenius
open Finset Equiv MulAction Subgroup
open scoped Classical
variable {p : Perm Label}

def orderedCount (d : ℕ) := ∑ n ∈ range d, powerCount d n * (powerCount d n - 1)
def unorderedCount (d : ℕ) := ∑ n ∈ range d, (powerCount d n * (powerCount d n - 1) +
  (powerCount d (n*2) - powerCount d n))

theorem cycle_counts (hs : Perm.sign p = 1)
    (ho : orderOf p = 2 ∨ orderOf p = 4 ∨ orderOf p = 7) :
    orderedCycles p * orderOf p = orderedCount (orderOf p) ∧
    unorderedCycles p * (orderOf p * 2) = unorderedCount (orderOf p) := by
  rw [ordered_burnside,unordered_burnside]
  simp only [power_count hs ho,orderedCount,unorderedCount,and_self]

theorem cases_four (hs : Perm.sign p = 1) (ho : orderOf p = 4) :
    orderedCycles p = 12 ∧ unorderedCycles p = 7 := by
  have hh := cycle_counts hs (.inr (.inl ho))
  rw [ho,show orderedCount 4 = 48 by decide,show unorderedCount 4 = 56 by decide] at hh
  omega

theorem cases_two (hs : Perm.sign p = 1) (ho : orderOf p = 2) :
    orderedCycles p = 24 ∧ unorderedCycles p = 13 := by
  have hh := cycle_counts hs (.inl ho)
  rw [ho,show orderedCount 2 = 48 by decide,show unorderedCount 2 = 52 by decide] at hh
  omega

theorem cases_seven (hs : Perm.sign p = 1) (ho : orderOf p = 7) :
    orderedCycles p = 6 ∧ unorderedCycles p = 3 := by
  have hh := cycle_counts hs (.inr (.inr ho))
  rw [ho,show orderedCount 7 = 42 by decide,show unorderedCount 7 = 42 by decide] at hh
  omega

theorem genus_by_counts {a b c : Perm Label} (sa : Perm.sign a = 1) (ha : orderOf a = 4)
    (sb : Perm.sign b = 1) (hb : orderOf b = 2) (sc : Perm.sign c = 1) (hc : orderOf c = 7)
    {g g' : ℤ} (hg : 2*g-2 = 42 - (orderedCycles a : ℤ) - orderedCycles b - orderedCycles c)
    (hg' : 2*g'-2 = 21 - (unorderedCycles a : ℤ) - unorderedCycles b - unorderedCycles c) :
    g = 1 ∧ g' = 0 := by
  have h₁ := cases_four sa ha
  have h₂ := cases_two sb hb
  have h₃ := cases_seven sc hc
  omega

end Septic.Frobenius
