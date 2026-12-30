import Septic.UnorderedField

/-! Записка 60. §4. Рекурсия Ньютона с произвольным числом переменных и повторениями. -/
namespace Septic.Cost
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {u v : Fin m → M} {x y : Fin n → M}

noncomputable def rev (x : Fin n → M) := (pointsPolynomial univ x).reverse

theorem rev_zero (x : Fin n → M) : (rev x).coeff 0 = 1 :=
  (newton_three univ x).1

theorem rev_prod (x : Fin n → M) : rev x = ∏ i, (1 - C (x i) * X) := by
  suffices ∀ s : Finset (Fin n), (pointsPolynomial s x).reverse =
      ∏ i ∈ s, (1 - C (x i) * X) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [pointsPolynomial,Polynomial.reverse,reflect_one]
  | @insert i s hi ih =>
    unfold pointsPolynomial at *
    rw [prod_insert hi,prod_insert hi,reverse_mul_of_domain,reverse_factor,ih]

theorem rev_coeff (x : Fin n → M) {j : ℕ} (hj : j ≤ n) :
    (rev x).coeff j = (pointsPolynomial univ x).coeff (n-j) := by
  have hn : (pointsPolynomial univ x).natDegree = n := by simp [pointsPolynomial]
  rw [rev,coeff_reverse,hn,revAt_le hj]

theorem deleted_coeff {P Q : M[X]} {a : M} (h : Q = P * (1 - C a * X)) (d : ℕ) :
    P.coeff d = ∑ j ∈ range (d+1), Q.coeff j * a ^ (d-j) := by
  have he : Q = P - C a * (P * X) := by rw [h];ring
  induction d with
  | zero => simp [he,coeff_C_mul]
  | succ d ih =>
    have hc : Q.coeff (d+1) = P.coeff (d+1) - a * P.coeff d := by
      rw [he,coeff_sub,coeff_C_mul,coeff_mul_X]
    rw [sum_range_succ,tsub_self,pow_zero,mul_one,hc]
    have hs : (∑ j ∈ range (d+1), Q.coeff j * a ^ (d+1-j)) = P.coeff d * a := by
      rw [ih,sum_mul]
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [show d+1-j=d-j+1 by omega,pow_succ,mul_assoc]
    rw [hs];ring

theorem newton (x : Fin n → M) (d : ℕ) :
    (rev x).coeff (d+1) * ((d:M)+1) =
      -∑ j ∈ range (d+1), (rev x).coeff j * ∑ i, x i ^ (d-j+1) := by
  let f (i : Fin n) : M[X] := 1 - C (x i) * X
  let P (i : Fin n) := ∏ j ∈ univ.erase i, f j
  have he : derivative (rev x) = ∑ i, P i * derivative (f i) := by
    rw [rev_prod]
    exact derivative_prod (s:=(univ : Finset (Fin n)).val) (f:=f)
  have hc (i) := deleted_coeff (P:=P i) (a:=x i) (Q:=rev x)
    ((rev_prod x).trans (prod_erase_mul univ f (mem_univ i)).symm) d
  have hd (i) : derivative (f i) = - C (x i) := by simp [f]
  rw [← coeff_derivative,he,finset_sum_coeff]
  simp only [hd,mul_neg,coeff_neg,coeff_mul_C,hc,sum_neg_distrib]
  congr 1
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  simp only [pow_succ,mul_assoc]

end Septic.Cost
