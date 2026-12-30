import Septic.MotionsFamily

/-! Записка 61. §5. Специализация aₘ = 1 и aⱼ = 0 при j < m даёт бином с простыми ненулевыми корнями. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}

theorem critical_binomial (M : Type) [Field M] (n m : ℕ) :
    critical n (X^n + X^m + 1 : M[X]) = C ((m:M)-n) * X^m - C (n:M) := by
  ext i
  rw [critical_coeff,coeff_add,coeff_add,coeff_one,coeff_X_pow,coeff_X_pow,
    coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C]
  split_ifs <;> subst_vars <;> simp_all
  ring

theorem binomial_simple [CharZero M] (hm : 0 < m) (hn : m < n) {w : M}
    (hw : (critical n (X^n + X^m + 1 : M[X])).IsRoot w) :
    w ≠ 0 ∧ (critical n (X^n + X^m + 1 : M[X])).rootMultiplicity w = 1 := by
  rw [critical_binomial] at hw ⊢
  let q : M[X] := C ((m:M)-n) * X^m - C (n:M)
  have he : eval 0 q ≠ 0 := by
    simp [q,zero_pow hm.ne',Nat.cast_ne_zero.mpr (hm.trans hn).ne']
  have hz : w ≠ 0 := fun h => he (by subst w;exact hw)
  have hq : q ≠ 0 := fun h => he (by rw [h,eval_zero])
  refine ⟨hz,le_antisymm ?_ ((rootMultiplicity_pos hq).mpr hw)⟩
  by_contra! h
  have hd := ((one_lt_rootMultiplicity_iff_isRoot hq).mp h).2
  unfold q at hd
  rw [IsRoot,derivative_sub,derivative_C_mul,derivative_X_pow,
    derivative_C,sub_zero,eval_mul,eval_C,eval_mul,eval_C,eval_pow,eval_X] at hd
  exact mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hn.ne))
    (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ hz)) hd

end Septic.Motions
