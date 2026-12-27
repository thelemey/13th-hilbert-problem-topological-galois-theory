import Septic.SixColumns

/-! Записка 43, лемма 4 в форме линейной независимости.
Столбцы выписаны в порядке исходной матрицы. -/
namespace Septic
open Module

variable {F k Ω : Type} [Field F] [Field k] [Field Ω] [Algebra F Ω] [Algebra k Ω]
    [CharZero Ω] {l : Label → Ω} {t b : Label → F}

theorem six_independent (h : SeparateSigns F l) (hi : Function.Injective t)
    (d : Derivation k Ω Ω) (hd : ∀ i, d (algebraMap F Ω (t i)) = algebraMap F Ω (b i))
    {j : Label} (hn : d (normalized (algebraMap F Ω ∘ t) j) ≠ 0) :
    let T := algebraMap F Ω ∘ t
    LinearIndependent Ω ![(1 : Label → Ω),T,T^2,algebraMap F Ω ∘ b,l,T*l] := by
  intro T
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have he (i : Label) : (c 4+c 5*algebraMap F Ω (t i))*l i =
      -c 3*algebraMap F Ω (b i) + -c 0 + -c 1*algebraMap F Ω (t i) +
        -c 2*algebraMap F Ω (t i)^2 := by
    have hh := congrFun hc i
    simp [Fin.sum_univ_succ,Pi.smul_apply,smul_eq_mul,T] at hh
    linear_combination hh
  obtain ⟨h₄,h₅,h₀,h₁,h₂,h₃⟩ := six_coefficients h hi d hd hn he
  simp only [neg_eq_zero] at h₀ h₁ h₂ h₃
  intro i
  fin_cases i <;> assumption

end Septic
