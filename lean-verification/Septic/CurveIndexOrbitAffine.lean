import Septic.CurveIndexOrbitWeights
import Septic.CurveIndexTrinomialLift

/-! Записка 04. §4. Свободные коэффициенты аффинного конуса в поле нормированных меток с переменным масштабом. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {k M R : Type} [Field k] [Field M] [Algebra k M] [CommRing R] [Algebra k R]
    {j : ℕ} {a b c : R} {s : M}

noncomputable def scaleCoeff (a : M) (n : ℕ) : M[X] := C a * X^n

theorem scale_trans (a : M) (ha : a ≠ 0) : Transcendental M (scaleCoeff a 7) := by
  apply Polynomial.transcendental
  · rw [scaleCoeff,natDegree_C_mul ha,natDegree_X_pow]
    decide
  apply mem_nonZeroDivisors_of_ne_zero
  rw [scaleCoeff,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]
  exact ha

theorem lift_identity (hj : j = 1 ∨ j = 2) (hs : s ≠ 0) :
    (-liftV j s)^(7-j)*s = -(liftU j s ^ 7) := by
  rcases hj with rfl|rfl <;> norm_num [liftV,liftU] <;> field_simp

theorem scaled_identity (hj : j = 1 ∨ j = 2) (hs : s ≠ 0) :
    (-scaleCoeff (liftV j s) 7)^(7-j) * C s = -((scaleCoeff (liftU j s) (7-j))^7) := by
  have he := congrArg (C : M →+* M[X]) (lift_identity hj hs)
  rw [map_mul,map_pow,map_neg,map_neg,map_pow] at he
  rw [scaleCoeff,scaleCoeff,← neg_mul,mul_pow,mul_pow,← pow_mul,← pow_mul,
    Nat.mul_comm 7 (7-j),mul_right_comm,he,neg_mul]

theorem scaled_independent (hj : j = 1 ∨ j = 2) (ht : Transcendental k s) :
    AlgebraicIndependent k (twoCoeffs (scaleCoeff (liftU j s) (7-j)) (scaleCoeff (liftV j s) 7)) := by
  have hn : s ≠ 0 := fun h => ht (h.symm ▸ isAlgebraic_zero)
  have he := scale_trans _ (lift_coefficients j hn).2
  exact independent_weights (independent_constant ht he) (fun h => he (h.symm ▸ isAlgebraic_zero))
    (scaled_identity hj hn)

end Septic.CurveIndex
