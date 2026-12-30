import Septic.QuarticMotionGradient

/-! Записка 62. §6. Остаток линейного приближения по степеням идеала. -/
namespace Septic.QuarticMotion
open Matrix Finset
open scoped Classical
variable {A I : Type} [CommRing A] 
    {J : Ideal A} {a x y z : I → A} {L : Matrix I I A} {F : (I → A) → I → A}
variable {k : Type} [Field k] [Algebra k A] {p q : MvPolynomial I k}
open MvPolynomial
variable [Fintype I] {P : I → MvPolynomial I k}

theorem gradient_error (hx : inside J (x-a)) (hy : inside J (y-a)) {n : ℕ}
    (hd : inside (J^(n+1)) (x-y)) (p : MvPolynomial I k) :
    aeval x p - aeval y p - gradientAt a (x-y) p ∈ J^(n+1+1) := by
  induction p using MvPolynomial.induction_on with
  | C b =>
    simp [gradientAt]
  | add p q hp hq =>
    rw [map_add,map_add,gradient_add,add_sub_add_comm,add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,gradient_mul,gradient_var,aeval_X,aeval_X,aeval_X,Pi.sub_apply]
    have he := Ideal.mul_mem_mul (eval_congruent hd p) (hx i)
    have hf := Ideal.mul_mem_mul (hd i) (eval_congruent hy p)
    rw [← pow_succ] at he hf
    have hu := add_mem (add_mem (Ideal.mul_mem_right (a i) _ hp) he) hf
    simp only [Pi.sub_apply] at hu
    convert hu using 1
    ring

noncomputable def polySystem (P : I → MvPolynomial I k) (x : I → A) : I → A :=
  fun i => aeval x (P i)

noncomputable def jacobianAt (P : I → MvPolynomial I k) (a : I → A) : Matrix I I A :=
  Matrix.of fun i j => aeval a (pderiv j (P i))

theorem poly_first (J : Ideal A) (a : I → A) (P : I → MvPolynomial I k) :
    FirstApprox J a (polySystem P) (jacobianAt P a) := by
  intro x y n hx hy hd i
  exact gradient_error hx hy hd (P i)

end Septic.QuarticMotion
