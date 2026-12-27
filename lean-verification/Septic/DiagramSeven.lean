import Septic.DiagramSample
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Записка 47. Семь ведущих столбцов обратимы, обе заданные
формы обращаются в нуль на всех парах вместе с первыми производными. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R]

def inputBlock (x t : Fin 7 → R) : Matrix (Fin 7) (Fin 7) R :=
  Matrix.of fun i j => x i ^ (j.val / 3) * t i ^ (j.val % 3)

namespace Sample

def block : Matrix (Fin 7) (Fin 7) F := inputBlock (fun i => (roots i).fst) targets

theorem inverse_block : Matrix.of leftInverse * block = 1 := by
  ext i j
  exact (show ∀ i j, (Matrix.of leftInverse * block) i j =
    (1 : Matrix (Fin 7) (Fin 7) F) i j by decide +kernel) i j

theorem det_block : block.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse inverse_block

theorem left_at_pairs : ∀ i, atPair leftForm (roots i) (t i) = 0 := by decide +kernel
theorem right_at_pairs : ∀ i, atPair rightForm (roots i) (t i) = 0 := by decide +kernel

theorem free_entries :
    leftForm 2 1 = 1 ∧ leftForm 2 2 = 0 ∧ rightForm 2 1 = 0 ∧ rightForm 2 2 = 1 := by
  decide +kernel

theorem members : ∀ i a b, member leftForm rightForm (branches i) a b = forms i a b :=
  by decide +kernel

theorem member_eq (i : Fin 3) : member leftForm rightForm (branches i) = forms i :=
  funext fun a => funext (members i a)

theorem at_pairs (i : Fin 3) (j : Fin 7) : atPair (forms i) (roots j) (t j) = 0 := by
  rw [← member_eq,atPair_member,left_at_pairs,right_at_pairs,mul_zero,add_zero]

end Sample
end Septic.Diagram
