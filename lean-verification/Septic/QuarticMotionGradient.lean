import Septic.QuarticMotionNewton
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Записка 62. §6. Значения и дифференциалы многочленов над алгеброй. -/
namespace Septic.QuarticMotion
open Matrix Finset
open scoped Classical
variable {A I : Type} [CommRing A] 
    {J : Ideal A} {a x y z : I → A} {L : Matrix I I A} {F : (I → A) → I → A}
variable {k : Type} [Field k] [Algebra k A] {p q : MvPolynomial I k}
open MvPolynomial

theorem eval_congruent (h : inside J (x-y)) (p : MvPolynomial I k) :
    aeval x p - aeval y p ∈ J := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C,aeval_C,sub_self];exact zero_mem _
  | add p q hp hq => rw [map_add,map_add,add_sub_add_comm];exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,aeval_X,aeval_X]
    have he : aeval x p * x i - aeval y p * y i =
        (aeval x p-aeval y p)*x i + aeval y p*(x i-y i) := by ring
    rw [he]
    exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (h i))

variable [Fintype I]

noncomputable def gradientAt (a x : I → A) (p : MvPolynomial I k) :=
  ∑ i, aeval a (pderiv i p) * x i

theorem gradient_add (a x : I → A) (p q : MvPolynomial I k) :
    gradientAt a x (p+q) = gradientAt a x p + gradientAt a x q := by
  simp only [gradientAt,map_add,add_mul,sum_add_distrib]

theorem gradient_mul (a x : I → A) (p q : MvPolynomial I k) :
    gradientAt a x (p*q) = aeval a p * gradientAt a x q + aeval a q * gradientAt a x p := by
  simp only [gradientAt,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [pderiv_mul,map_add,map_mul,map_mul]
  ring

theorem gradient_var (a x : I → A) (i : I) :
    gradientAt a x (X i : MvPolynomial I k) = x i := by
  unfold gradientAt
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    rw [pderiv_X_of_ne hj.symm,map_zero,zero_mul]
  simp

end Septic.QuarticMotion
