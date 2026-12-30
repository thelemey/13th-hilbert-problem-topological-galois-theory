import Septic.CurveIndexTripleArray

/-! Записка 04. §6. Два закона перемены знака и нули на повторяющихся индексах. -/
namespace Septic.CurveIndex
open Module Module.End Finset Equiv Price Price.JM
open scoped Classical
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {s : ℕ → Module.End k V} {n i j : ℕ}
    {p : List ℤ} {L : List (List ℤ)}
open Equiv.Perm
variable {ρ : Perm (Fin 7) →* Module.End k V} {v : V}

structure SignedArray (a : Array3 V) : Prop where
  repeats : ∀ i j l, ¬ Apart i j l → a i j l = 0
  swap12 : ∀ i j l, a j i l = -a i j l
  swap23 : ∀ i j l, a i l j = -a i j l

theorem SignedArray.rotate {a : Array3 V} (h : SignedArray a) (i j l : Pt) :
    a j l i = a i j l := by
  rw [h.swap23 j i l,h.swap12 i j l,neg_neg]

theorem HookVector.signs (h : HookVector ρ v) : SignedArray (triple ρ v) := by
  refine ⟨fun _ _ _ hn => if_neg hn,?_,?_⟩
  · intro i j l
    by_cases ha : Apart i j l
    · obtain ⟨h₄,h₅,h₆⟩ := put_last i j l ha
      have hh := h.move (putLast i j l) 5 4 6
      rw [h₄,h₅,h₆] at hh
      have hv : triple ρ v 5 4 6 = -v := by
        exact (h.tail (adj 4)).trans (h.right _ (by decide) (by decide))
      rw [← hh,hv,map_neg]
      exact congrArg Neg.neg ((show triple ρ v i j l = ρ (putLast i j l) v from if_pos ha).symm)
    have hb : ¬ Apart j i l := fun he => ha ⟨he.1.symm,he.2.2,he.2.1⟩
    simp only [triple,if_neg ha,if_neg hb,neg_zero]
  · intro i j l
    by_cases ha : Apart i j l
    · obtain ⟨h₄,h₅,h₆⟩ := put_last i j l ha
      have hh := h.move (putLast i j l) 4 6 5
      rw [h₄,h₅,h₆] at hh
      have hv : triple ρ v 4 6 5 = -v := by
        exact (h.tail (adj 5)).trans (h.right _ (by decide) (by decide))
      rw [← hh,hv,map_neg]
      exact congrArg Neg.neg ((show triple ρ v i j l = ρ (putLast i j l) v from if_pos ha).symm)
    have hb : ¬ Apart i l j := fun he => ha ⟨he.2.1,he.1,he.2.2.symm⟩
    simp only [triple,if_neg ha,if_neg hb,neg_zero]

end Septic.CurveIndex
