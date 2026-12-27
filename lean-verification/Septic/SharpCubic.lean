import Septic.CubicAtInfinity
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Записка 41, предложение 8. У специализации при a=b=0
нет рационального корня. Здесь вычисляется невозможность уже
для целого корня после умножения на старший коэффициент.
Множитель 243 устраняет дроби в приближении. -/
namespace Septic.Sharp
open Polynomial

variable {R : Type} [CommRing R]

def lead (x : R) := 8*x^3 + 44*x^2 - 12*x - 1
def second (x : R) := 3*x^3 + 52*x^2 - 26*x + 1
def third (x : R) := 22*x^2 - 15*x + 3
def last (x : R) := 3*x^2 - 3*x + 1
def cubic (x t : R) := lead x*t^3 + second x*t^2 + third x*t + last x

def approximation (x : R) := -(729*x^3)-3564*x^2+4158*x+3161

def residual (x : R) := -(481013154*x^5)-222358851*x^4+24225036687*x^3+
  65439498321*x^2+63542994696*x+33466886324

theorem residual_identity (x : R) :
    monicValue (243*second x) (243^2*third x*lead x)
      (243^3*last x*lead x^2) (approximation x) = residual x := by
  unfold monicValue approximation second third last lead residual
  ring

theorem rescale (b c d t u : R) :
    monicValue (u*b) (u^2*c) (u^3*d) (u*t) = u^3 * monicValue b c d t := by
  unfold monicValue
  ring

theorem to_monic (x t : R) :
    monicValue (second x) (third x*lead x) (last x*lead x^2) (lead x*t) =
      lead x^2 * cubic x t := by
  unfold monicValue cubic
  ring

variable {k : Type} [Field k] [CharZero k]

theorem no_integral_root (r : k[X]) :
    monicValue (second X) (third X*lead X) (last X*lead X^2) r ≠ 0 := by
  intro hr
  have he := rescale (second X) (third X*lead X) (last X*lead X^2) r 243
  rw [hr,mul_zero,← mul_assoc,← mul_assoc] at he
  apply no_polynomial_root (s := approximation X) _ _ _ _ _ _ _ he
  · unfold second
    compute_degree!
  · unfold third lead
    compute_degree!
  · unfold last lead
    compute_degree!
  · unfold approximation
    compute_degree!
  · rw [show approximation (X : k[X])+243*second X = 9072*X^2-2160*X+3404 by
      unfold approximation second; ring]
    compute_degree!
  · rw [residual_identity]
    unfold residual
    compute_degree!
  · rw [residual_identity]
    have hd : (residual (X : k[X])).natDegree = 5 := by unfold residual; compute_degree!
    intro hz
    simp [hz] at hd

end Septic.Sharp
