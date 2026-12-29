import Septic.NinetyPolynomial

/-! Записка 52. В нулевом слое ровно три точки с кратностями 4, 2 и 1. -/
namespace Septic.Ninety
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {l t x y s : F}

theorem power_order (t z : F) (n : ℕ) :
    ((X-C z)^n).rootMultiplicity t = if t = z then n else 0 := by
  split_ifs with he
  · rw [he,rootMultiplicity_X_sub_C_pow]
  apply rootMultiplicity_eq_zero
  rw [IsRoot,eval_pow,eval_sub,eval_X,eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr he)

theorem at_zero (l t : F) :
    (poly l 0).rootMultiplicity t =
      (if t = 0 then 4 else 0) + (if t = 1 then 2 else 0) + (if t = l then 1 else 0) := by
  have ha := ((monic_X_sub_C (0:F)).pow 4).mul ((monic_X_sub_C 1).pow 2)
  have he : poly l 0 = (X-C 0)^4*(X-C 1)^2*(X-C l) := by simp [poly]
  rw [he,rootMultiplicity_mul (ha.mul (monic_X_sub_C l)).ne_zero,
    rootMultiplicity_mul ha.ne_zero,power_order,power_order,rootMultiplicity_X_sub_C]

theorem zero_set : f l t = 0 ↔ t = 0 ∨ t = 1 ∨ t = l := by
  simp [f,sub_eq_zero,or_assoc]

theorem Parameter.zero_fiber [CharZero F] (h : Parameter l) :
    (poly l 0).rootMultiplicity 0 = 4 ∧
    (poly l 0).rootMultiplicity 1 = 2 ∧
    (poly l 0).rootMultiplicity l = 1 := by
  simp [at_zero,h.ne_zero,h.ne_one,h.ne_zero.symm,h.ne_one.symm]

end Septic.Ninety
