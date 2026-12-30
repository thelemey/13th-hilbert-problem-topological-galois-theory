import Septic.QuarticMotionLogTube

/-! Записка 62. §9. Степенной карте трёх дисков соответствует умножение логарифмов. -/
namespace Septic.QuarticMotion
open Function Set Topology
open scoped Classical
variable {m : ℕ}

noncomputable def diskPower (hm : 0 < m) : C(punctured, punctured) where
  toFun z := ⟨fun i => (z.val i)^m,fun i =>
    ⟨pow_ne_zero _ (z.property i).1,by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (z.property i).2 hm.ne'⟩⟩
  continuous_toFun := (continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).pow m).subtype_mk _

noncomputable def dilate (hm : 0 < m) : C(logTube, logTube) where
  toFun z := ⟨fun i => m • z.val i,fun i => by
    rw [Complex.re_nsmul,nsmul_eq_mul]
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hm) (z.property i)⟩
  continuous_toFun := (continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).const_smul m).subtype_mk _

theorem exp_dilate (hm : 0 < m) (a : logTube) :
    expThree (dilate hm a) = diskPower hm (expThree a) := by
  apply Subtype.ext
  funext i
  change Complex.exp (m • a.val i) = Complex.exp (a.val i)^m
  rw [nsmul_eq_mul,Complex.exp_nat_mul]

end Septic.QuarticMotion
