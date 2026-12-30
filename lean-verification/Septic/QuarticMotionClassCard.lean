import Septic.QuarticMotionCycleClasses
import Mathlib.GroupTheory.Perm.Centralizer

/-! Записка 62. §6. Размеры всех классов в S₇ и порядки централизаторов. -/
namespace Septic.QuarticMotion
open Finset Equiv Equiv.Perm
open scoped Nat

def classFiber (i : Fin 15) : Finset (Perm (Fin 7)) :=
  univ.filter (fun g => g.cycleType = classType i)

theorem class_data : ∀ i : Fin 15,
    let m := classType i
    (m.sum ≤ 7 ∧ ∀ a ∈ m, 2 ≤ a) ∧
    (7 - m.sum)! * m.prod * (∏ n ∈ m.toFinset, (m.count n)!) = centralWeight (classRow i) ∧
    0 < centralWeight (classRow i) ∧ classSize i * centralWeight (classRow i) = 7! := by
  decide +kernel

theorem class_card (i : Fin 15) : (classFiber i).card = classSize i := by
  obtain ⟨hm,hc,hp,hs⟩ := class_data i
  have he := card_of_cycleType_mul_eq (Fin 7) (classType i)
  rw [Fintype.card_fin,if_pos hm,hc,← hs] at he
  exact Nat.eq_of_mul_eq_mul_right hp he

theorem disjoint_classes : (univ : Finset (Fin 15)).toSet.PairwiseDisjoint classFiber := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro p h₁ h₂
  exact hij (distinct_types ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2))

theorem all_classes : univ.biUnion classFiber = univ := by
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_biUnion disjoint_classes,card_univ,Fintype.card_perm,Fintype.card_fin]
  simp only [class_card,class_total]
  decide

end Septic.QuarticMotion
