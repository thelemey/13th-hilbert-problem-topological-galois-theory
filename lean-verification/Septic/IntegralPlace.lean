import Septic.AdicSum
import Septic.Reduction
import Mathlib.RingTheory.Valuation.Integral

/-! Записки 45–46. Места одномерного поля функций, тривиальные
на поле констант. Целость сохраняется при нормализации аффинной прямой. -/
namespace Septic
open Polynomial
open scoped WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M] {x : M}

def CurvePlace (F : Type) [Field F] [Algebra F M] (v : Valuation M ℤᵐ⁰) : Prop :=
  Function.Surjective v ∧ ∀ a : F, v (algebraMap F M a) ≤ 1

variable {v : Valuation M ℤᵐ⁰}

theorem integral_place {A : Type} [CommRing A] [Algebra A M]
    (ha : ∀ a : A, v (algebraMap A M a) ≤ 1) (hx : IsIntegral A x) : v x ≤ 1 := by
  letI : Algebra A v.integer := ((algebraMap A M).codRestrict v.integer ha).toAlgebra
  letI : IsScalarTower A v.integer M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp hx.tower_top

theorem CurvePlace.integral_polynomial (h : CurvePlace F v) (hx : v x ≤ 1) (p : F[X]) :
    v (aeval x p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact v.map_add_le hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,map_mul,map_pow]
    exact mul_le_one₀ (h.2 a) (WithZero.zero_le _) (pow_le_one₀ (WithZero.zero_le _) hx)

theorem CurvePlace.integral_closure [Algebra F[X] M]
    (he : ∀ p : F[X], algebraMap F[X] M p = aeval x p)
    (h : CurvePlace F v) (hx : v x ≤ 1) (a : integralClosure F[X] M) :
    v (algebraMap (integralClosure F[X] M) M a) ≤ 1 :=
  integral_place (A := F[X]) (fun p => by rw [he];exact h.integral_polynomial hx p) a.property

end Septic
