import Septic.MotionsHamilton
import Septic.MotionsCritical

/-! Записка 62. §§2,4. Явная первообразная J и многочлен U из формулы (6). -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}

variable {a b c : M}

noncomputable def J (a b c : M) : M[X] :=
  -C a * X^4 - C (5/3 : M) * C b * X^3 - 3 * C c * X^2 - 7 * X

noncomputable def U (a b c : M) : M[X] :=
  -2 * C a * X^4 - C (8/3 : M) * C b * X^3 - 4 * C c * X^2

theorem J_degree (a b c : M) : (J a b c).natDegree ≤ 4 := by
  unfold J
  compute_degree!

theorem U_degree (a b c : M) : (U a b c).natDegree ≤ 4 := by
  unfold U
  compute_degree!

variable [CharZero M]

theorem derivative_J (a b c : M) : derivative (J a b c) = critical 7 (septic a b c) := by
  have hh : (3 : M[X]) * C (5/3 : M) = 5 := by
    simpa using congrArg (C : M →+* M[X]) (show (3:M) * (5/3) = 5 by norm_num)
  norm_num [J,critical,septic,derivative_mul,derivative_pow]
  have hc (n : ℕ) [n.AtLeastTwo] : C (OfNat.ofNat n : M) = (OfNat.ofNat n : M[X]) :=
    map_ofNat C _
  rw [hc 2,hc 3,hc 4,hc 7]
  linear_combination -(C b * X^2) * hh

theorem third_diff (D : Derivation k M M) : D (5/3) = 0 := by
  have hh := congrArg D (show (3:M) * (5/3) = 5 by norm_num)
  rw [D.leibniz] at hh
  have h₃ : D 3 = 0 := D.map_natCast 3
  have h₅ : D 5 = 0 := D.map_natCast 5
  rw [h₃,h₅,smul_zero,add_zero,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

omit [CharZero M] in
theorem parameter_motion (D : Derivation k M M) (a b c : M) :
    diff D (septic a b c) = C (D a) * X^3 + C (D b) * X^2 + C (D c) * X := by
  simp only [septic,map_add,Derivation.leibniz,diff_X_pow,diff_X,diff_C,
    smul_eq_mul,Derivation.map_one_eq_zero]
  ring

theorem formula_six (D : Derivation k M M) (a b c : M) :
    diff D (J a b c) - X * diff D (septic a b c) = U (D a) (D b) (D c) := by
  have hh : C (8/3 : M) = C (5/3 : M) + 1 := by
    rw [← map_one (C : M →+* M[X]),← map_add]
    congr 1
    norm_num
  rw [parameter_motion]
  simp only [J,U,hh,map_sub,map_neg,Derivation.leibniz,diff_X_pow,diff_X,
    diff_C,third_diff,map_zero,smul_eq_mul,show diff D 3 = 0 from (diff D).map_natCast 3,
    show diff D 7 = 0 from (diff D).map_natCast 7]
  ring

theorem J_motion
    (hx : eval w (septic a b c) = 0) (D : Derivation k M M) :
    D (eval w (J a b c)) = eval w (U (D a) (D b) (D c)) := by
  rw [← formula_six,eval_sub,eval_mul,eval_X,diff_eval,derivative_J,
    critical,eval_sub,eval_mul,eval_mul,eval_X,hx,mul_zero,root_motion D hx]
  ring

end Septic.QuarticMotion
