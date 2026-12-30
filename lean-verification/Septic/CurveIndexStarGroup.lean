import Septic.CurveIndexStarSubgroup
import Septic.CurveIndexStarRealize
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Записка 04. §7. Точная группа стабилизатора как группа корней из единицы. -/
namespace Septic.CurveIndex
open Finset Equiv
open scoped Classical
variable {k : Type} [Field k] {x : Label → k} {g : A7} {t : k}

instance rotation_ne (x : Label → k) : NeZero (rotationOrder x) := by
  constructor
  unfold rotationOrder
  split_ifs <;> decide

variable [CharZero k]

noncomputable def Star.rotations (h : Star x) :
    projectiveStabilizer x ≃* rootsOfUnity (rotationOrder x) k := by
  let f := fun p : projectiveStabilizer x =>
    rootsOfUnity.mkOfPowEq (factor p) (h.rotation (scales_factor p))
  have hi : Function.Injective f := by
    intro p q he
    exact h.factor_injective (congrArg (fun z : rootsOfUnity (rotationOrder x) k => z.val.val) he)
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨g,hg⟩ := h.realize ((mem_rootsOfUnity' _ _).mp z.property)
    let p : projectiveStabilizer x := ⟨g,z.val.val,z.val.ne_zero,hg⟩
    exact ⟨p,Subtype.ext (Units.ext (h.scalar_unique (scales_factor p) hg))⟩
  exact { Equiv.ofBijective f ⟨hi,hs⟩ with
    map_mul' := fun p q => Subtype.ext (Units.ext (h.factor_mul p q)) }

theorem Star.order [IsAlgClosed k] (h : Star x) :
    Nat.card (projectiveStabilizer x) = rotationOrder x := by
  rw [Nat.card_congr h.rotations.toEquiv,HasEnoughRootsOfUnity.natCard_rootsOfUnity]

theorem Star.index [IsAlgClosed k] (h : Star x) :
    (projectiveStabilizer x).index =
      if ∑ i, x i ^ 6 = 0 then 360 else if ∃ i, x i = 0 then 840 else 2520 := by
  have hc : Nat.card A7 = 2520 := by
    rw [A7,nat_card_alternatingGroup,Nat.card_fin];decide
  apply Nat.mul_right_cancel (show 0 < Nat.card (projectiveStabilizer x) from Nat.card_pos)
  rw [Subgroup.index_mul_card,hc,h.order]
  unfold rotationOrder
  split_ifs <;> decide

end Septic.CurveIndex
