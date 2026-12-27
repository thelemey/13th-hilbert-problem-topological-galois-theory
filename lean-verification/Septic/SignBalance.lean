import Septic.SignProfile

/-! Записка 45, §§5–6. Формула (6) и существование одного
из трёх разбиений с малым вкладом в сумму порядков. -/
namespace Septic
open Finset SignProfile
variable {ι : Type} {Z : Finset ι} {d : ι → SignProfile} {m ε W : ι → ℤ}
    {h : ℤ} {g : ℕ}

structure SignBalance (Z : Finset ι) (d : ι → SignProfile)
    (m ε W : ι → ℤ) (h : ℤ) (g : ℕ) : Prop where
  positive : 0 < h
  diagonal : ∑ P ∈ Z, m P = 2*h
  sections : ∑ P ∈ Z, W P = 35*h
  ramification : 3*h - ∑ P ∈ Z, ε P ≤ 4*(g:ℤ)-4
  weights : ∀ P ∈ Z, (d P).LocalWeight (m P) (ε P) (W P)

theorem SignBalance.low (b : SignBalance Z d m ε W h g) :
    ∃ P ∈ Z, (d P).ordinaryLow ∨ (d P).markedLow 2 ∨ (d P).markedLow 3 := by
  by_contra hn
  have he : ∑ P ∈ Z, 20 * m P ≤ ∑ P ∈ Z, W P := by
    refine sum_le_sum fun P hP => le_of_not_gt fun hw => hn ⟨P,hP,?_⟩
    exact (b.weights P hP).bounds.2.2.2.2.2 hw
  rw [← mul_sum,b.diagonal,b.sections] at he
  have hh := b.positive
  omega

theorem SignBalance.total (b : SignBalance Z d m ε W h g) :
    (∑ P ∈ Z, cost (m P) (ε P) (W P)) = 75 * (3*h - ∑ P ∈ Z, ε P) := by
  unfold cost
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,b.diagonal,b.sections]
  ring

theorem SignBalance.upper (b : SignBalance Z d m ε W h g) :
    (∑ P ∈ Z, cost (m P) (ε P) (W P)) ≤ 300*((g:ℤ)-1) := by
  rw [b.total]
  have hr := b.ramification
  omega

end Septic
