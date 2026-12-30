import Septic.QuarticMotionRepeated
import Septic.QuarticMotionPrimitive

/-! Записка 62. §4. В пределе J не представляет постоянный вектор. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}

variable [CharZero M] {i j : Label} {a b c : M}

theorem J_positive (a b c : M) : 0 < (J a b c).natDegree := by
  by_contra! h
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  have hh : eval 0 (derivative (J a b c)) = -7 := by
    rw [derivative_J,critical]
    simp [septic]
  rw [he,derivative_C,eval_zero] at hh
  norm_num at hh

theorem derivative_vanishes (hf : sevenPolynomial x = septic a b c)
    (hij : i ≠ j) (he : x i = x j) :
    eval (x i) (derivative (J a b c)) = 0 := by
  obtain ⟨hu,hv⟩ := repeated_zero hij he
  rw [derivative_J,← hf,critical,eval_sub,eval_mul,eval_mul,hv,hu,mul_zero,mul_zero,sub_zero]

theorem J_nonconstant (hf : sevenPolynomial x = septic a b c)
    (hc : (univ.image x).card = 4) (hij : i ≠ j) (he : x i = x j) :
    ∃ l, eval (x l) (J a b c) ≠ eval (x 0) (J a b c) := by
  by_contra! h
  exact constant_forces_simple h hc (J_degree ..) (J_positive ..) i
    (derivative_vanishes hf hij he)

end Septic.QuarticMotion
