import Septic.Simple
import Mathlib.Tactic.FinCases

/-! Записка 39, §1. Элементарный сертификат существования 3-цикла
при наличии полного сдвига и подходящего 5-цикла. Проверяются шесть
возможных порядков трёх оставшихся меток. -/
namespace Septic
open Equiv Equiv.Perm

def five (a b c : Label) : Perm Label :=
  swap 0 c * swap 0 b * swap 0 a * swap 0 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private theorem certificate (a b c : Label) (ha : a = 2 ∨ a = 3 ∨ a = 4)
    (hb : b = 2 ∨ b = 3 ∨ b = 4) (hc : c = 2 ∨ c = 3 ∨ c = 4)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i j : ℕ, ((finRotate 7 ^ i * five a b c ^ j) ^ 2).IsThreeCycle := by
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    rcases hc with rfl|rfl|rfl <;> try contradiction
  · exact ⟨1,4,card_support_eq_three_iff.mp (by decide +kernel)⟩
  · exact ⟨3,2,card_support_eq_three_iff.mp (by decide +kernel)⟩
  · exact ⟨2,3,card_support_eq_three_iff.mp (by decide +kernel)⟩
  · exact ⟨1,3,card_support_eq_three_iff.mp (by decide +kernel)⟩
  · exact ⟨2,4,card_support_eq_three_iff.mp (by decide +kernel)⟩
  · exact ⟨3,3,card_support_eq_three_iff.mp (by decide +kernel)⟩

private theorem five_word (p : Perm Label) (h₀ : p 0 = 1)
    (h₅ : p 5 = 5) (h₆ : p 6 = 6)
    (a b c : Label) (ha : a = 2 ∨ a = 3 ∨ a = 4)
    (hb : b = 2 ∨ b = 3 ∨ b = 4) (hc : c = 2 ∨ c = 3 ∨ c = 4)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : p 1 = a) (h₂ : p a = b) (h₃ : p b = c) (h₄ : p c = 0) :
    p = five a b c := by
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    rcases hc with rfl|rfl|rfl <;> try contradiction
  all_goals
    apply Equiv.ext
    intro x
    fin_cases x <;>
      first | exact h₀ | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅ | exact h₆

theorem three_word (p : Perm Label) (h₀ : p 0 = 1)
    (h₅ : p 5 = 5) (h₆ : p 6 = 6) (hp : p ^ 5 = 1) :
    ∃ i j : ℕ, ((finRotate 7 ^ i * p ^ j) ^ 2).IsThreeCycle := by
  let a := p 1
  let b := p a
  let c := p b
  have h₄ : p c = 0 := by
    have hh := DFunLike.congr_fun hp (0 : Label)
    simp only [pow_succ,pow_zero,Perm.mul_apply,Perm.one_apply,h₀] at hh
    exact hh
  have h₁ : p 1 = a := rfl
  have h₂ : p a = b := rfl
  have h₃ : p b = c := rfl
  have ha₁ : a ≠ 1 := fun h => one_ne_zero (p.injective (h.trans h₀.symm))
  have ha₀ : a ≠ 0 := by
    intro h
    have he : c = 0 := by unfold c b; rw [h,h₀,h₁,h]
    rw [he,h₀] at h₄
    contradiction
  have hb₁ : b ≠ 1 := fun h => ha₀ (p.injective (h.trans h₀.symm))
  have hb₀ : b ≠ 0 := by
    intro h
    have he : c = 1 := by unfold c; rw [h,h₀]
    rw [he,h₁] at h₄
    exact ha₀ h₄
  have hc₁ : c ≠ 1 := fun h => hb₀ (p.injective (h.trans h₀.symm))
  have hc₀ : c ≠ 0 := by intro h; rw [h,h₀] at h₄; contradiction
  have hab : a ≠ b := p.injective.ne ha₁.symm
  have hac : a ≠ c := p.injective.ne hb₁.symm
  have hbc : b ≠ c := p.injective.ne hab
  have avoid (y : Label) (hy : p y = y) (hn : (1 : Label) ≠ y) :
      a ≠ y ∧ b ≠ y ∧ c ≠ y := by
    have ha : a ≠ y := fun h => hn (p.injective (h.trans hy.symm))
    have hb : b ≠ y := fun h => ha (p.injective (h.trans hy.symm))
    exact ⟨ha,hb,fun h => hb (p.injective (h.trans hy.symm))⟩
  obtain ⟨ha₅,hb₅,hc₅⟩ := avoid 5 h₅ (by decide)
  obtain ⟨ha₆,hb₆,hc₆⟩ := avoid 6 h₆ (by decide)
  have rest (i : Label) (h : i ≠ 0) (h' : i ≠ 1) (h'' : i ≠ 5) (h''' : i ≠ 6) :
      i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> first | contradiction | decide
  have ha := rest a ha₀ ha₁ ha₅ ha₆
  have hb := rest b hb₀ hb₁ hb₅ hb₆
  have hc := rest c hc₀ hc₁ hc₅ hc₆
  have he := five_word p h₀ h₅ h₆ a b c ha hb hc hab hac hbc h₁ h₂ h₃ h₄
  exact he.symm ▸ certificate a b c ha hb hc hab hac hbc

end Septic
