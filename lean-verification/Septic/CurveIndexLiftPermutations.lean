import Septic.CurveIndexLiftWords
import Septic.Triples

/-! Записка 04. §2, лемма 3. Явные перестановки для двух силовских подгрупп. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Equiv Equiv.Perm
open scoped Classical

def liftRot : A7 := ⟨swap 0 1 * swap 1 2 * swap 2 3 * swap 4 5,
  mem_alternatingGroup.mpr (by simp)⟩
def liftFlip : A7 := ⟨swap 0 1 * swap 2 3,mem_alternatingGroup.mpr (by simp)⟩
def liftFirst : A7 := ⟨swap 0 1 * swap 1 2,mem_alternatingGroup.mpr (by simp)⟩
def liftLast : A7 := ⟨swap 4 5 * swap 5 6,mem_alternatingGroup.mpr (by simp)⟩

theorem flip_relations : liftFlip^2 = 1 ∧ (liftFlip*liftRot)^2 = 1 ∧
    Commute (liftRot^2) liftFlip := by
  refine ⟨?_,?_,?_⟩ <;> apply Subtype.ext <;> apply Equiv.ext <;> intro i <;>
    fin_cases i <;> decide

theorem triple_relations : liftFirst^3 = 1 ∧ liftLast^3 = 1 ∧
    Commute liftFirst liftLast := by
  refine ⟨?_,?_,?_⟩ <;> apply Subtype.ext <;> apply Equiv.ext <;> intro i <;>
    fin_cases i <;> decide

theorem liftWord_inj {m n : ℕ} (x y : A7)
    (h : ∀ i j : Fin m × Fin n, (liftWord m n x y i).val 0 = (liftWord m n x y j).val 0 →
      (liftWord m n x y i).val 4 = (liftWord m n x y j).val 4 → i = j) :
    Function.Injective (liftWord m n x y) := fun i j he => h i j (by rw [he]) (by rw [he])

set_option maxRecDepth 8192 in
theorem liftRot_inj : Function.Injective (liftWord 4 2 liftRot liftFlip) := by
  apply liftWord_inj
  decide

set_option maxRecDepth 8192 in
theorem liftTriple_inj : Function.Injective (liftWord 3 3 liftFirst liftLast) := by
  apply liftWord_inj
  decide

end Septic.CurveIndex
