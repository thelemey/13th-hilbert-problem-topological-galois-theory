import Septic.AttainedTwo
import Septic.FractionValues
import Mathlib.Algebra.Polynomial.RingDivision

/-! Записка 44, §8. Числитель и знаменатель построенной дроби,
их взаимная простота и критические точки на проективной прямой. -/
namespace Septic
open Polynomial
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p q : K}

noncomputable def criticalFactor (p : K) := (X - C p)^2

theorem critical_degree (p : K) : (criticalFactor p).natDegree = 2 := by
  rw [criticalFactor,natDegree_pow,natDegree_X_sub_C]

theorem critical_coprime (hn : p ≠ q) :
    IsCoprime (criticalFactor p) (criticalFactor q) :=
  (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hn).isUnit).pow

theorem critical_determinant (p q : K) :
    derivative (criticalFactor p) * criticalFactor q -
      criticalFactor p * derivative (criticalFactor q) =
      C (2*(p-q)) * (X-C p) * (X-C q) := by
  simp only [criticalFactor,derivative_pow,derivative_C,derivative_X,
    map_mul,map_sub,map_ofNat,Nat.cast_ofNat,sub_zero]
  ring

theorem critical_values {x : Label → Ω} (p q : K) (hd : ∀ i, x i ≠ algebraMap K Ω q) :
    FractionValues (criticalFactor p) (criticalFactor q) x
      (criticalImage (algebraMap K Ω p) (algebraMap K Ω q) x) := by
  constructor
  · intro i
    simpa [criticalFactor] using pow_ne_zero 2 (sub_ne_zero.mpr (hd i))
  · intro i
    simp only [criticalFactor,criticalImage,moving,map_pow,map_sub,aeval_X,aeval_C,div_pow]
    exact mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr (hd i)))

end Septic
