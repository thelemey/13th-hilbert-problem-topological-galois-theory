import Septic.CongruencePower
import Mathlib.RingTheory.Nilpotent.Basic

/-! Записка 27, §2. Унипотентный случай и образы конечных целочисленных алгебр. -/
namespace Septic.Congruence
open Polynomial
variable {A : Type} [Ring A] [Algebra ℚ A] {a : A} {n : ℕ}

theorem unipotent_adjoin (hu : IsNilpotent (a-1)) (hn : 0 < n) :
    a ∈ Algebra.adjoin ℚ {a^n} := by
  let b := (3 : ℚ)⁻¹ • (a-1)
  have hi : IsIntegral ℤ b := by
    obtain ⟨j,hj⟩ := hu.smul ((3 : ℚ)⁻¹)
    refine ⟨X^j,monic_X_pow j,?_⟩
    rw [← aeval_def,map_pow,aeval_X]
    exact hj
  have he : 1 + 3*b = a := by
    have hh : (3 : ℚ) • b = a-1 := smul_inv_smul₀ (by norm_num) _
    rw [Algebra.smul_def,map_ofNat] at hh
    rw [hh,add_sub_cancel]
  simpa only [he] using power_adjoin hi hn

theorem integral_adjoin {T : Type} [Ring T] [Module.Finite ℤ T]
    (j : T →ₐ[ℤ] A) {x b : T} (h : x = 1+3*b) (hn : 0 < n) :
    j x ∈ Algebra.adjoin ℚ {j x ^ n} := by
  have hi : IsIntegral ℤ (j b) := IsIntegral.map j (IsIntegral.of_finite ℤ b)
  rw [h,map_add,map_one,map_mul,map_ofNat]
  exact power_adjoin hi hn

end Septic.Congruence
