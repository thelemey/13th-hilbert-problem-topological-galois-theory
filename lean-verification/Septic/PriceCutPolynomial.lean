import Septic.PriceSections

/-! Записка 58. §8. Моническое линейное уравнение общей гиперплоскости и все его коэффициенты. -/
namespace Septic.Price
open Finset MvPolynomial IntermediateField Module
open scoped Classical WithZero IntermediateField
variable {k U M : Type} [Field k] [Field U] [Field M] [Algebra k U]
    [Algebra k M] [Algebra U M] [IsScalarTower k U M] {n : ℕ}
    {f : Fin n → U} {t : Fin n → M} {q : Fin n}

noncomputable def cutPolynomial (f : Fin n → U) : MvPolynomial (Fin (n+1)) U :=
  X 0 - ∑ i, C (f i) * X i.succ

theorem cut_coeff_zero (f : Fin n → U) :
    coeff (Finsupp.single 0 1) (cutPolynomial f) = 1 := by
  simp [cutPolynomial,coeff_sum,coeff_C_mul,coeff_X',Finsupp.single_eq_single_iff]

theorem cut_coeff_succ (f : Fin n → U) (i : Fin n) :
    coeff (Finsupp.single i.succ 1) (cutPolynomial f) = -f i := by
  simp [cutPolynomial,coeff_sum,coeff_C_mul,coeff_X',Finsupp.single_eq_single_iff]

theorem cut_tail {c : Fin (n+1) →₀ ℕ}
    (hc : c ∈ (∑ i, C (f i) * X i.succ : MvPolynomial (Fin (n+1)) U).support) :
    ∃ i : Fin n, Finsupp.single i.succ 1 = c := by
  by_contra! h
  exact mem_support_iff.mp hc (by simp [coeff_sum,coeff_C_mul,coeff_X',h])

theorem cut_all (f : Fin n → U) (c : Fin (n+1) →₀ ℕ) :
    coeff c (cutPolynomial f) = 0 ∨ coeff c (cutPolynomial f) = 1 ∨
      ∃ i, coeff c (cutPolynomial f) = -f i := by
  by_cases h : c = Finsupp.single 0 1
  · exact Or.inr (Or.inl (h.symm ▸ cut_coeff_zero f))
  by_cases hs : c ∈ (∑ i, C (f i) * X i.succ : MvPolynomial (Fin (n+1)) U).support
  · obtain ⟨i,rfl⟩ := cut_tail hs
    exact Or.inr (Or.inr ⟨i,cut_coeff_succ f i⟩)
  left
  rw [cutPolynomial,coeff_sub,coeff_X',if_neg (Ne.symm h),
    not_ne_iff.mp (mt mem_support_iff.mpr hs),sub_zero]

theorem cut_monic (f : Fin n → U) :
    MonomialOrder.lex.leadingCoeff (cutPolynomial f) = 1 := by
  let m : MonomialOrder (Fin (n+1)) := MonomialOrder.lex
  unfold cutPolynomial
  rw [m.leadingCoeff_sub_of_lt,m.leadingCoeff_X]
  rw [m.degree_X]
  unfold m
  apply (MonomialOrder.lex.degree_lt_iff (by rw [MonomialOrder.lex_lt_iff];use 0;simp)).mpr
  intro c hc
  obtain ⟨i,rfl⟩ := cut_tail hc
  rw [MonomialOrder.lex_lt_iff]
  use 0
  simp

end Septic.Price
