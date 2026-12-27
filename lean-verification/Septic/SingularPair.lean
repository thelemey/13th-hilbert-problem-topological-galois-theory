import Septic.ProjectivePair

/-! Записка 44, §6. Вырожденная матрица даёт объединение
одной вертикали и одной горизонтали, включая постоянные случаи. -/
namespace Septic
variable {M : Type} [Field M] {t x : Label → M}

def SingularPair (t x : Label → M) : Prop :=
  ∃ p q, ∀ i, t i = p ∨ x i = q

theorem WeakPair.dichotomy (h : WeakPair t x) : ProjectivePair t x ∨ SingularPair t x := by
  obtain ⟨a,b,c,d,hn,he⟩ := h
  by_cases hd : a*d-b*c ≠ 0
  · exact .inl ⟨a,b,c,d,hd,he⟩
  push Not at hd
  right
  by_cases hc : c = 0
  · subst c
    simp only [mul_zero,sub_zero] at hd
    by_cases hz : d = 0
    · subst d
      have ha : a ≠ 0 := by
        intro h
        have hb : b = 0 := by simpa [h,eq_comm] using he 0
        simp [h,hb] at hn
      refine ⟨-b/a,0,fun i => Or.inl ((eq_div_iff ha).mpr ?_)⟩
      linear_combination -(he i)
    · have ha := (mul_eq_zero.mp hd).resolve_right hz
      subst a
      refine ⟨0,b/d,fun i => Or.inr ((eq_div_iff hz).mpr ?_)⟩
      linear_combination he i
  · refine ⟨-d/c,a/c,fun i => ?_⟩
    have hu : (c*t i+d)*(c*x i-a) = 0 := by
      linear_combination c*(he i) - hd
    rcases mul_eq_zero.mp hu with h₁|h₂
    · exact .inl ((eq_div_iff hc).mpr (by linear_combination h₁))
    · exact .inr ((eq_div_iff hc).mpr (by linear_combination h₂))

end Septic
