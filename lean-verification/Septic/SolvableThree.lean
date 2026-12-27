import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-! Записка 47. Разрешимость S₃ через коммутативность ядра знака. -/
namespace Septic.Diagram
open Equiv

set_option maxHeartbeats 1500000 in
theorem solvable_three : IsSolvable (Perm (Fin 3)) := by
  let f := Perm.sign (α := Fin 3)
  have hc : ∀ a b : Perm (Fin 3), Perm.sign a = 1 → Perm.sign b = 1 → a*b = b*a := by
    decide +kernel
  haveI : IsSolvable f.ker := isSolvable_of_comm fun a b =>
    Subtype.ext (hc _ _ a.property b.property)
  exact solvable_of_ker_le_range f.ker.subtype f (by rw [Subgroup.range_subtype])

theorem order_three {G : Type} [Group G] (f : G →* Perm (Fin 3)) (hi : Function.Injective f) :
    Nat.card G ≤ 6 ∧ IsSolvable G := by
  letI := solvable_three
  refine ⟨le_trans (Nat.card_le_card_of_injective f hi) ?_,solvable_of_solvable_injective hi⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  decide

end Septic.Diagram
