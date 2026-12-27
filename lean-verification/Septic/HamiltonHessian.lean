import Septic.HamiltonPoints

/-! Записка 44, лемма 2. В гамильтоновой координате гессиан
теряет два старших коэффициента. У простого корня он не исчезает. -/
namespace Septic
open Polynomial Finset

variable {M : Type} [Field M] {x : Label → M}

noncomputable def hessian7 (P : M[X]) :=
  7*P*(derivative (derivative P))-6*(derivative P)^2

theorem hamilton_tail [CharZero M] (h : Hamilton x) :
    ∃ Q : M[X], Q.natDegree ≤ 3 ∧ sevenPolynomial x = X^7 + Q := by
  refine ⟨sevenPolynomial x-X^7,?_,(add_sub_cancel _ _).symm⟩
  obtain ⟨h₆,h₅,h₄⟩ := (seven_coefficients x).mp h
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_sub,coeff_X_pow]
  by_cases h' : n ≤ 7
  · interval_cases n <;> simp [h₆,h₅,h₄,seven_leading]
  rw [if_neg (by omega),sub_zero]
  exact coeff_eq_zero_of_natDegree_lt (by rw [seven_degree]; omega)

theorem hessian_tail (Q : M[X]) :
    hessian7 (X^7+Q) = 7*X^7*(derivative (derivative Q)) +
      294*X^5*Q - 84*X^6*(derivative Q) + 7*Q*(derivative (derivative Q)) -
      6*(derivative Q)^2 := by
  unfold hessian7
  simp only [map_add,derivative_X_pow,derivative_C_mul]
  norm_num [map_ofNat]
  ring

theorem hamilton_hessian [CharZero M] (h : Hamilton x) :
    (hessian7 (sevenPolynomial x)).natDegree ≤ 8 := by
  obtain ⟨Q,hq,he⟩ := hamilton_tail h
  have hd : (derivative Q).natDegree ≤ 2 := (natDegree_derivative_le Q).trans
    (Nat.sub_le_sub_right hq 1)
  have hd' : (derivative (derivative Q)).natDegree ≤ 1 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hd 1)
  rw [he,hessian_tail]
  repeat' apply natDegree_add_le_of_degree_le
  all_goals
    try rw [natDegree_neg]
    refine natDegree_mul_le.trans ?_
    first
      | refine (Nat.add_le_add_right natDegree_mul_le _).trans ?_
      | skip
    simp only [natDegree_ofNat,natDegree_X,natDegree_pow]
    omega

theorem hessian_at_simple [CharZero M] {P : M[X]} {a : M} (h : eval a P = 0)
    (hd : eval a (derivative P) ≠ 0) : eval a (hessian7 P) ≠ 0 := by
  simp [hessian7,h,hd]

theorem hessian_not_zero [CharZero M] (hi : Function.Injective x) :
    hessian7 (sevenPolynomial x) ≠ 0 := by
  let Q := ∏ i ∈ univ.erase (0 : Label), (X - C (x i))
  have he : sevenPolynomial x = (X-C (x 0))*Q :=
    (mul_prod_erase univ (fun i => X-C (x i)) (mem_univ 0)).symm
  have hn : eval (x 0) Q ≠ 0 := by
    simp only [Q,eval_prod,eval_sub,eval_X,eval_C]
    exact prod_ne_zero_iff.mpr fun i h => sub_ne_zero.mpr (hi.ne (mem_erase.mp h).1.symm)
  intro hz
  have h : eval (x 0) (hessian7 (sevenPolynomial x)) ≠ 0 := by
    apply hessian_at_simple
    · simp [he]
    · simpa [he,derivative_mul] using hn
  exact h (by rw [hz,eval_zero])

end Septic
