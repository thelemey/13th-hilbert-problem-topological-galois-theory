import Septic.CurveIndexSquareSums
import Septic.CurveIndexCycleForms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Записка 04. §6. Приведение индексов кососимметричного массива к возрастающему порядку. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm Threshold.Fano
open scoped Classical
variable {K : Type} [Field K] {c : Array3 K}

theorem SignedArray.order12 (h : SignedArray c) (i j l : Pt) (_hh : j < i) :
    c i j l = -c j i l := h.swap12 _ _ _

theorem SignedArray.order23 (h : SignedArray c) (i j l : Pt) (_hh : l < j) :
    c i j l = -c i l j := h.swap23 _ _ _

theorem SignedArray.rep12 (h : SignedArray c) (i l : Pt) : c i i l = 0 :=
  h.repeats _ _ _ (by simp [Apart])

theorem SignedArray.rep23 (h : SignedArray c) (i l : Pt) : c i l l = 0 :=
  h.repeats _ _ _ (by simp [Apart])

theorem SignedArray.rep13 (h : SignedArray c) (i l : Pt) : c i l i = 0 :=
  h.repeats _ _ _ (by simp [Apart])

structure LocalSystem (c : Array3 K) : Prop extends SignedArray c where
  boundary : ∀ i j, ∑ l, c l i j = 0
  flip : ∀ i j l, c (sixPerm i) (sixPerm j) (sixPerm l) = -c i j l
  star : ∀ i, starSum c i = 0
  fano : ∀ x, planeSum c x = 0

theorem LocalSystem.rotate_last (h : LocalSystem c) (i j l : Label) :
    c ((sixPerm^2) i) ((sixPerm^2) j) ((sixPerm^2) l) = c i j l := by
  rw [pow_two,Perm.mul_apply,Perm.mul_apply,Perm.mul_apply,h.flip,h.flip,neg_neg]

end Septic.CurveIndex
