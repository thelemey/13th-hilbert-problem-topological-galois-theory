import Septic.QuarticMotionCycleNorm
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fin.VecNotation

/-! Записка 62. §6. Представители пятнадцати классов сопряжённости и их типы. -/
namespace Septic.QuarticMotion
open Finset Equiv Equiv.Perm
open scoped Nat

def classRow (i : Fin 15) : CycleRow := cycleRows.get i

def classType : Fin 15 → Multiset ℕ :=
  ![0,{2},{2,2},{2,2,2},{3},{2,3},{2,2,3},{3,3},{4},{2,4},{3,4},{5},{2,5},{6},{7}]

def classSize : Fin 15 → ℕ :=
  ![1,21,105,105,70,420,210,280,210,630,420,504,504,840,720]

def classPerm : Fin 15 → Perm (Fin 7) :=
  ![1,
    swap 0 1,
    swap 0 1 * swap 2 3,
    swap 0 1 * swap 2 3 * swap 4 5,
    swap 0 1 * swap 1 2,
    swap 0 1 * swap 2 3 * swap 3 4,
    swap 0 1 * swap 2 3 * swap 4 5 * swap 5 6,
    swap 0 1 * swap 1 2 * swap 3 4 * swap 4 5,
    swap 0 1 * swap 1 2 * swap 2 3,
    swap 0 1 * swap 2 3 * swap 3 4 * swap 4 5,
    swap 0 1 * swap 1 2 * swap 3 4 * swap 4 5 * swap 5 6,
    swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4,
    swap 0 1 * swap 2 3 * swap 3 4 * swap 4 5 * swap 5 6,
    swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5,
    swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5 * swap 5 6]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2600000 in
theorem representative_type : ∀ i, (classPerm i).cycleType = classType i := by
  decide +kernel

theorem distinct_types : Function.Injective classType := by
  intro u v
  exact (show ∀ i j, classType i = classType j → i = j by decide +kernel) u v

theorem class_total : ∑ i, classSize i = 5040 := by decide +kernel

end Septic.QuarticMotion
