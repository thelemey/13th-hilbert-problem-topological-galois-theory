import Septic.MonoTriples

/-! Записка 45, §§5–6. Разбиение знаков с меньшей частью A.
При равенстве размера частей допустимы обе ориентации. -/
namespace Septic
open Finset

structure SignProfile where
  A : Finset Label
  mark : Option Label
  small : A.card ≤ 3
  outside : ∀ i, mark = some i → i ∉ A

namespace SignProfile

def LocalWeight (d : SignProfile) (m ε W : ℤ) : Prop :=
  0 < m ∧ 0 ≤ ε ∧ ε ≤ 1 ∧
    ((d.mark = none ∧ ε = 0 ∧ W = 2*m*monoCount d.A.card) ∨
    (d.mark ≠ none ∧ ∃ r s : ℤ, 0 < r ∧ 0 < s ∧ r+s = 2*m ∧
      W = r*monoCount (d.A.card+1) + s*monoCount d.A.card))

def cost (m ε W : ℤ) := 130*m - 75*ε - W

def ordinaryLow (d : SignProfile) := d.mark = none ∧ d.A.card = 3

def markedLow (d : SignProfile) (n : ℕ) := d.mark ≠ none ∧ d.A.card = n

variable {d : SignProfile} {m ε W : ℤ}

theorem LocalWeight.bounds (h : d.LocalWeight m ε W) :
    0 ≤ cost m ε W ∧ W ≤ 70*m ∧
    (d.ordinaryLow → 120 ≤ cost m ε W) ∧
    (d.markedLow 2 → 40 ≤ cost m ε W) ∧
    (d.markedLow 3 → 45 ≤ cost m ε W) ∧
    (W < 20*m → d.ordinaryLow ∨ d.markedLow 2 ∨ d.markedLow 3) := by
  have hc := d.small
  have h₀ : monoCount 0 = 35 := by decide
  have h₁ : monoCount 1 = 20 := by decide
  have h₂ : monoCount 2 = 10 := by decide
  have h₃ : monoCount 3 = 5 := by decide
  have h₄ : monoCount 4 = 5 := by decide
  unfold cost ordinaryLow markedLow
  obtain ⟨hm,he,he',hh⟩ := h
  rcases hh with ⟨hn,hz,hw⟩|⟨hn,r,s,hr,hs,hh,hw⟩
  · interval_cases hA : d.A.card <;> simp [hn,h₀,h₁,h₂,h₃] at hw ⊢ <;> omega
  · interval_cases hA : d.A.card <;> simp [hn,h₀,h₁,h₂,h₃,h₄] at hw ⊢ <;> omega

theorem unmarked_table :
    (fun i : Fin 4 => 2 * monoCount i) = ![70,40,20,10] := by
  funext i; fin_cases i <;> decide

theorem marked_table :
    (fun i : Fin 4 => monoCount (i.val+1) + monoCount i) = ![55,30,15,10] := by
  funext i; fin_cases i <;> decide

end SignProfile
end Septic
