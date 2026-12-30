import Septic.TangentCritical
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Data.Fin.VecNotation

/-! Записка 61, §3. Устранение критического корня w без деления на b и c.
Получаем одно ненулевое препятствие одновременно для всех трёх корней. -/
namespace Septic.TangentExample
open Polynomial
noncomputable section

def witness {A : Type} [CommRing A] (a b c : A) : A :=
  let l := 1225*b-416*c^2
  let m := 1372*a-160*b*c
  49*m^2-26*c*l*m+10*b*l^2

variable {k M : Type} [Field k] [Field M] [Algebra k M] {a b c w : M}

theorem generic [CharZero k] (hi : AlgebraicIndependent k ![a,b,c]) :
    witness a b c ≠ 0 := by
  intro h
  let Q : MvPolynomial (Fin 3) k := witness (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
  have he : Q = 0 := by
    apply hi
    simpa [Q,witness] using h
  have hc := congrArg (MvPolynomial.aeval (![1,0,0] : Fin 3 → k)) he
  norm_num [Q,witness,show (![1,0,0] : Fin 3 → k) 2 = 0 by rfl] at hc

variable [CharZero M]

theorem eliminate (hr : 7 + 6*c*w + 5*b*w^2 + 4*a*w^3 = 0)
    (hd : 84*a*w^3 + 75*b*w^2 + 48*c*w = 0) : witness a b c = 0 := by
  have hw : w ≠ 0 := by
    rintro rfl
    norm_num at hr
  have hg : 49 + 26*c*w + 10*b*w^2 = 0 := by
    apply (mul_eq_zero.mp (show 3 * (49 + 26*c*w + 10*b*w^2) = 0 by
      linear_combination 21*hr - hd)).resolve_left (by norm_num)
  have hq : 16*c + 25*b*w + 28*a*w^2 = 0 := by
    apply (mul_eq_zero.mp (show w * (16*c + 25*b*w + 28*a*w^2) = 0 by
      linear_combination 7*hr - hg)).resolve_left hw
  let l := 1225*b-416*c^2
  let m := 1372*a-160*b*c
  have hl : l + m*w = 0 := by
    apply (mul_eq_zero.mp (show w * (l + m*w) = 0 by
      unfold l m
      linear_combination 49*hq - 16*c*hg)).resolve_left hw
  change 49*m^2 - 26*c*l*m + 10*b*l^2 = 0
  linear_combination m^2*hg + (10*b*(l-m*w)-26*c*m)*hl

omit [CharZero M] in
theorem critical_eq (hr : eval w (R (f a b c)) = 0) :
    7 + 6*c*w + 5*b*w^2 + 4*a*w^3 = 0 := by
  rw [critical] at hr
  simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_neg,eval_ofNat] at hr
  linear_combination -hr

theorem no_persistence [CharZero k] (hi : AlgebraicIndependent k ![a,b,c])
    (hr : eval w (R (f a b c)) = 0) {v : M}
    (hv : eval w (derivative (X^2)) + v = 0) :
    eval w (R (X*S a b c w)) + eval w (derivative (R (f a b c)))*v ≠ 0 := by
  rw [(speed w v).mp hv,obstruction hr,expanded]
  intro hd
  exact generic hi (eliminate (critical_eq hr) hd)

theorem incompatible [CharZero k] (hi : AlgebraicIndependent k ![a,b,c])
    (hr : eval w (R (f a b c)) = 0) :
    ¬ ∃ v : M,
      eval w (derivative (X^2)) + eval w (derivative (derivative (P w)))*v = 0 ∧
      eval w (R (X*S a b c w)) + eval w (derivative (R (f a b c)))*v = 0 := by
  rintro ⟨v,hv,he⟩
  rw [(common_root w).2,eval_one,one_mul] at hv
  exact no_persistence hi hr hv he

omit [CharZero M] in
theorem at_zero (hr : eval w (R (f a 0 0)) = 0) :
    eval w (R (X*S a 0 0 w)) + eval w (derivative (R (f a 0 0)))*(-2*w) = -147 := by
  rw [obstruction hr,expanded]
  linear_combination 21 * critical_eq hr

end
end Septic.TangentExample
