import Septic.QuarticMotionLeading
import Septic.QuarticMotionBlockOperators
import Septic.QuarticMotionInputRatios

/-! Записка 62. §8. Линейная проекция из формулы (9). -/
namespace Septic.QuarticMotion
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {q d y : Label → M} {U W Z e f : M} {p : Fin 3 → M}
    {i j l : Label}

noncomputable def projectNine (q : Label → M) (P : M[X]) : (Label → M) →ₗ[M] (Label → M) where
  toFun y i := innerPart q y i / eval (q i) (derivative P)
  map_add' x y := by funext i;rw [map_add,Pi.add_apply,Pi.add_apply,add_div]
  map_smul' a x := by funext i;rw [map_smul,Pi.smul_apply,Pi.smul_apply];exact mul_div_assoc _ _ _

theorem projection_nine [CharZero M] (hd : BlockSums q d)
    (hp : quartic U W Z = factor q - C f)
    (h : ∀ i, response q d U W Z p i - response q d U W Z p 0 = e * y i) :
    d = e • projectNine q (quartic U W Z) y := by
  have hh : response q d U W Z p = e • y + response q d U W Z p 0 • (1 : Label → M) := by
    funext i
    simpa only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using
      sub_eq_iff_eq_add.mp (h i)
  have he := (projections hd U W Z p).1
  rw [hh,map_add,map_smul,map_smul,inner_one,smul_zero,add_zero] at he
  funext i
  change d i = e * (innerPart q y i / eval (q i) (derivative (quartic U W Z)))
  rw [← mul_div_assoc,eq_div_iff (slope_ne hp i)]
  exact (congrFun he i).symm

theorem projective_ratios (he : e ≠ 0) (hy : d = e • y) (i j l : Label) :
    twoRatios d i j l = twoRatios y i j l := by
  simp only [hy,twoRatios,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ he]

end Septic.QuarticMotion
