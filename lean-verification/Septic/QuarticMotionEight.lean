import Septic.QuarticMotionJet
import Septic.QuarticMotionPolynomial

/-! Записка 62. §5. Формула (8) в каждой координате. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
open Polynomial
variable {U W Z : M} {A B C' : k} {α β γ : Resid V}

noncomputable def velocity (A B C' t s α β γ : M) : M :=
  eval t (derivative (quartic A B C')) * s + α*t^3 + β*t^2 + γ*t

theorem quartic_eval (U W Z x : M) :
    eval x (quartic U W Z) = x^4 + U*x^3 + W*x^2 + Z*x := by
  simp [quartic,poly]

theorem quartic_derivative (U W Z x : M) :
    eval x (derivative (quartic U W Z)) = 4*x^3 + 3*U*x^2 + 2*W*x + Z := by
  change eval x (derivative (Polynomial.C (1:M) * Polynomial.X^4 +
    Polynomial.C U * Polynomial.X^3 + Polynomial.C W * Polynomial.X^2 +
    Polynomial.C Z * Polynomial.X)) = _
  norm_num [derivative_C_mul,derivative_pow]
  ring

theorem formula_eight (hr : OverBase V r) (hx : Jet r c x a u)
    (hU : Jet r c U A α) (hW : Jet r c W B β) (hZ : Jet r c Z C' γ) :
    Jet r c (eval x (quartic U W Z)) (eval a (quartic A B C'))
      (velocity (r A) (r B) (r C') (r a) u α β γ) := by
  have hh := (((hx.pow hr 4).add (hU.mul (hx.pow hr 3) hr)).add
    (hW.mul (hx.pow hr 2) hr)).add (hZ.mul hx hr)
  rw [quartic_eval,quartic_eval,velocity,quartic_derivative]
  convert hh using 1
  norm_num
  ring

end Septic.QuarticMotion
