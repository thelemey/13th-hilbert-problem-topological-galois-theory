import Septic.HasseGradedDet
import Septic.HasseLeadingPowers
import Septic.HasseSorted
import Septic.HasseCycleContributions

/-! Записка 55. §5. Весовая граница для всех миноров и точный вклад бесконечности как минора действия на слое Y⁷+Y=0. -/
namespace Septic.HasseWitt
open Finset Polynomial
variable {k : Type} [Field k] {four : Bool}

namespace InfinityChart

def topMatrix (k : Type) [Field k] (J I : Parts four) :
    Matrix (Positions four) (Positions four) k :=
  Matrix.of fun j i => (topPowers k (17 * part I i)).get (part J j)

theorem weighted_minor (J I : Parts four) :
    Graded ((wedgeMatrix (X:k[X]) J I).det * X^partWeight J)
      (17 * partWeight I) (topMatrix k J I).det := by
  let v (i : Positions four) := (X:k[X])^part J i
  let d (i : Positions four) := 17 * part I i
  let A := wedgeMatrix (X:k[X]) J I
  have he (i j : Positions four) : Graded (v i * A i j) (d j) (topMatrix k J I i j) := by
    rw [mul_comm]
    exact leading_entry k _ _ (mem_Icc.mp (pick J i).property).2
  have h := graded_det (Matrix.of fun i j => v i * A i j) d (topMatrix k J I) he
  have hv : ∏ i, v i = X^partWeight J := by
    rw [← pick_weight,← Finset.prod_pow_eq_pow_sum]
    rfl
  have hd : ∑ i, d i = 17 * partWeight I := by
    rw [← pick_weight,mul_sum]
    rfl
  rw [Matrix.det_mul_column,hv,hd,mul_comm (X^_)] at h
  exact h

theorem diagonal_minor (I : Parts four) :
    Graded (wedgeMatrix (X:k[X]) I I).det (16 * partWeight I) (topMatrix k I I).det := by
  apply graded_unshift (m:=partWeight I)
  rw [show 16 * partWeight I + partWeight I = 17 * partWeight I by omega]
  exact weighted_minor I I

theorem at_infinity [CharP k 17] (I : Parts four) :
    Cycles.contribution k 17 I = (topMatrix k I I).det := by
  rw [Cycles.contribution,if_pos (by decide : (17 : Fin 18).val = 17)]
  exact (diagonal_minor I).2

theorem top_expansion [CharP k 17] {y : k} (hy : y^7+y = 0) (i : ℕ) :
    y^(17*i) = (topPowers k (17*i)).get 0 +
      ∑ j : Fin 6, (topPowers k (17*i)).get (j.val+1) * y^(j.val+1) := by
  rw [← eval_top hy]
  simp [Fin.sum_univ_succ,Seven.eval,Seven.get]
  ring

end InfinityChart

end Septic.HasseWitt
