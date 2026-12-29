import Septic.HasseMinors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

/-! Записка 55. §5. Сравнение целочисленного алгоритма для миноров с определителем из Mathlib. -/
namespace Septic.HasseWitt
open Finset Polynomial
variable {R : Type} [CommRing R]

def block (t : R) (J I r : ℕ) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun j i => entry t (slot J j.val) (slot I i.val)

def exteriorSize (four : Bool) : ℕ := if four then 4 else 2

theorem pair_formula (hs : (16:R) = -1) (t : R) (J I : ℕ) :
    minor false t J I = (block t J I 2).det := by
  simp only [minor,Bool.false_eq_true,↓reduceIte,pairMinor,hs,Matrix.det_fin_two,block,
    Matrix.of_apply,Fin.val_zero,Fin.val_one]
  ring

set_option maxHeartbeats 1500000 in
theorem four_formula (hs : (16:R) = -1) (t : R) (J I : ℕ) :
    minor true t J I = (block t J I 4).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [minor,↓reduceIte,fourMinor,pairMinor,hs,Fin.sum_univ_succ,
    Matrix.det_fin_three,Matrix.submatrix_apply,Matrix.of_apply,block,
    Fin.val_succ,Fin.val_zero,Fin.val_one,Fin.succAbove]
  simp +decide
  ring

theorem minor_formula (hs : (16:R) = -1) (four : Bool) (t : R) (J I : ℕ) :
    minor four t J I = (block t J I (exteriorSize four)).det := by
  cases four
  · exact pair_formula hs t J I
  · exact four_formula hs t J I

end Septic.HasseWitt
