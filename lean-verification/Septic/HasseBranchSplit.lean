import Septic.FrobeniusAugmentation
import Mathlib.LinearAlgebra.Determinant

/-! Записка 55. §4. Разложение семи координат по константам и собственным векторам транспозиции (1 2). -/
namespace Septic.HasseWitt
open Finset Module
open scoped Classical
variable {R : Type} [CommRing R] {d : R}

namespace Branch

def chart (R : Type) [CommRing R] : (Label → R) →ₗ[R] (Fin 6 → R) where
  toFun x i := if i = 0 then x 1 - x 2 else
    if i = 1 then (x 1 - x 0) + (x 2 - x 0) else x i.succ - x 0
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> abel
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> ring

def adapt (R : Type) [CommRing R] : (Label → R) →ₗ[R] (Label → R) where
  toFun x := Fin.cons (x 0) (chart R x)
  map_add' x y := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp only [Fin.cons_succ,map_add,Pi.add_apply]
  map_smul' c x := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp only [Fin.cons_succ,map_smul,Pi.smul_apply,RingHom.id_apply]

theorem adapt_zero (x : Label → R) : adapt R x 0 = x 0 := rfl
theorem adapt_succ (x : Label → R) (i : Fin 6) : adapt R x i.succ = chart R x i :=
  by simp [adapt]

def restore (d : R) (x : Label → R) : Label → R := fun i =>
  if i = 0 then x 0 else if i = 1 then x 0 + d * (x 1 + x 2) else
  if i = 2 then x 0 + d * (x 2 - x 1) else x 0 + x i

theorem restore_adapt (hd : 2*d = 1) (x : Label → R) : restore d (adapt R x) = x := by
  funext i
  fin_cases i
  · rfl
  · change x 0 + d * ((x 1 - x 2) + ((x 1 - x 0) + (x 2 - x 0))) = x 1
    linear_combination (x 1 - x 0) * hd
  · change x 0 + d * (((x 1 - x 0) + (x 2 - x 0)) - (x 1 - x 2)) = x 2
    linear_combination (x 2 - x 0) * hd
  all_goals exact add_sub_cancel _ _

theorem adapt_restore (hd : 2*d = 1) (x : Label → R) : adapt R (restore d x) = x := by
  funext i
  fin_cases i
  · rfl
  · change x 0 + d * (x 1 + x 2) - (x 0 + d * (x 2 - x 1)) = x 1
    linear_combination x 1 * hd
  · change (x 0 + d * (x 1 + x 2) - x 0) + (x 0 + d * (x 2 - x 1) - x 0) = x 2
    linear_combination x 2 * hd
  all_goals exact add_sub_cancel_left _ _

def adapted (hd : 2*d = 1) : (Label → R) ≃ₗ[R] (Label → R) where
  __ := adapt R
  invFun := restore d
  left_inv := restore_adapt hd
  right_inv := adapt_restore hd


end Branch

end Septic.HasseWitt
