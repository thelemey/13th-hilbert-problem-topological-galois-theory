import Septic.SignProfile

/-! Записка 45, §6. Транзитивность на малой части разбиения
с одновременным переносом отдельной отмеченной метки. -/
namespace Septic
open Finset MulAction
variable {A B : Finset Label} {n : ℕ} {i j : Label}

def shiftLabels (g : A7) (A : Finset Label) := A.image (g • ·)

theorem shift_labels_eq (g : A7) (ha : A.card = n) (hb : B.card = n)
    (h : ∀ l, g • (A.orderEmbOfFin ha l) = B.orderEmbOfFin hb l) : shiftLabels g A = B := by
  apply Finset.coe_injective
  rw [shiftLabels,coe_image,← range_orderEmbOfFin A ha,← range_orderEmbOfFin B hb,
    ← Set.range_comp]
  exact congrArg Set.range (funext h)

theorem move_three_labels (ha : A.card = 3) (hb : B.card = 3) :
    ∃ g : A7, shiftLabels g A = B := by
  obtain ⟨g,hg⟩ := moveTriple (A.orderEmbOfFin ha).toEmbedding (B.orderEmbOfFin hb).toEmbedding
  exact ⟨g,shift_labels_eq g ha hb (fun l => DFunLike.congr_fun hg l)⟩

private def markedEmb (ha : A.card = n) (hi : i ∉ A) : Fin (n+1) ↪ Label where
  toFun := Fin.cons i (A.orderEmbOfFin ha)
  inj' := by
    intro x y
    refine Fin.cases ?_ (fun u => ?_) x <;> refine Fin.cases ?_ (fun v => ?_) y
    · exact fun _ => rfl
    · simp only [Fin.cons_zero,Fin.cons_succ]
      intro h
      exact False.elim (hi (h.symm ▸ A.orderEmbOfFin_mem ha v))
    · simp only [Fin.cons_zero,Fin.cons_succ]
      intro h
      exact False.elim (hi (h ▸ A.orderEmbOfFin_mem ha u))
    · simp only [Fin.cons_succ]
      exact fun he => congrArg Fin.succ ((A.orderEmbOfFin ha).injective he)

theorem move_marked_labels (hn : n ≤ 3) (ha : A.card = n) (hb : B.card = n)
    (hi : i ∉ A) (hj : j ∉ B) :
    ∃ g : A7, g • i = j ∧ shiftLabels g A = B := by
  letI : IsMultiplyPretransitive A7 Label (Nat.card Label - 2) :=
    AlternatingGroup.isMultiplyPretransitive Label
  letI : IsMultiplyPretransitive A7 Label (n+1) :=
    isMultiplyPretransitive_of_le (n := Nat.card Label - 2)
      (by simp [Label]; omega) (Nat.sub_le _ _)
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq A7 (markedEmb ha hi) (markedEmb hb hj)
  have he (l) : g • (markedEmb ha hi l) = markedEmb hb hj l := DFunLike.congr_fun hg l
  refine ⟨g,he 0,shift_labels_eq g ha hb (fun l => ?_)⟩
  simpa [markedEmb] using he l.succ

end Septic
