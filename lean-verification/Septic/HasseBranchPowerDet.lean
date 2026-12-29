import Septic.HasseBranchQuotient
import Mathlib.LinearAlgebra.Vandermonde

/-! Записка 55. §4. Определитель шести степенных столбцов в собственных координатах. -/
namespace Septic.HasseWitt
open Finset Module
open scoped Classical
variable {R : Type} [CommRing R] {d : R}

namespace Branch

open Matrix
set_option maxRecDepth 9000
set_option maxHeartbeats 600000

noncomputable def reduced (x : Label → R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j => chart R (fun a => x a ^ (j.val+1)) i

noncomputable abbrev enlarged (x : Label → R) : Matrix Label Label R :=
  LinearMap.toMatrix' (adapt R) * vandermonde x

theorem enlarged_apply (x : Label → R) (i j : Label) :
    enlarged x i j = adapt R (fun a => x a ^ j.val) i := by
  exact congrFun (LinearMap.toMatrix'_mulVec (adapt R) (fun a => x a ^ j.val)) i

theorem enlarged_zero (x : Label → R) : enlarged x 0 0 = 1 := by
  rw [enlarged_apply,adapt_zero,Fin.val_zero,pow_zero]

theorem enlarged_succ (x : Label → R) (i : Fin 6) : enlarged x i.succ 0 = 0 := by
  rw [enlarged_apply,adapt_succ]
  simp only [Fin.val_zero,pow_zero,chart_const,Pi.zero_apply]

theorem enlarged_minor (x : Label → R) :
    (enlarged x).submatrix Fin.succ Fin.succ = reduced x := by
  ext i j
  rw [submatrix_apply,enlarged_apply,adapt_succ]
  rfl

theorem enlarged_det (x : Label → R) :
    (enlarged x).det = (LinearMap.toMatrix' (adapt R)).det * (vandermonde x).det := by
  simp only [enlarged,Matrix.det_mul]

theorem determinant (x : Label → R) :
    (reduced x).det = (LinearMap.toMatrix' (adapt R)).det * (vandermonde x).det := by
  rw [← enlarged_det x]
  rw [det_succ_column_zero (enlarged x),Fin.sum_univ_succ]
  simp only [enlarged_zero,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,
    enlarged_minor,enlarged_succ,mul_zero,zero_mul,sum_const_zero,add_zero]

theorem adapt_unit (hd : 2*d = 1) : IsUnit (LinearMap.toMatrix' (adapt R)).det := by
  have hi : (adapted hd).symm.toLinearMap.comp (adapt R) = LinearMap.id :=
    LinearMap.ext (restore_adapt hd)
  have he := congrArg LinearMap.toMatrix' hi
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id] at he
  exact Matrix.isUnit_det_of_left_inverse he


end Branch

end Septic.HasseWitt
