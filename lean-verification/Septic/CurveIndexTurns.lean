import Septic.QuarticMotionClassSums
import Septic.Simple
import Mathlib.Data.Fintype.CardEmbedding

/-! Записка 04. §6. Действие на упорядоченных тройках с точностью до циклического сдвига. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm QuarticMotion
open scoped Classical
variable {p : ℕ} {t : Perm Label}

theorem ordered_count : Nat.card Triple = 210 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  decide

def Turns (t : Perm Label) (v : Fin 3 → Label) : Prop :=
  (t (v 0) = v 0 ∧ t (v 1) = v 1 ∧ t (v 2) = v 2) ∨
  (t (v 0) = v 1 ∧ t (v 1) = v 2 ∧ t (v 2) = v 0) ∨
  (t (v 0) = v 2 ∧ t (v 1) = v 0 ∧ t (v 2) = v 1)

instance (t : Perm Label) (v : Fin 3 → Label) : Decidable (Turns t v) := by
  unfold Turns;infer_instance

theorem Turns.move {v : Triple} (h : Turns t v) (g : Perm Label) :
    Turns (g * t * g⁻¹) (g • v : Triple) := by
  change Turns (g * t * g⁻¹) (fun i => g (v i))
  simp only [Turns,Perm.mul_apply,Perm.inv_apply_self,g.injective.eq_iff]
  exact h

theorem turn_family {j : Fin 15} (hc : t.cycleType = classType j)
    (a : Fin p → Fin 3 → Label) (hi : ∀ i, ∀ b c, a i b = a i c → b = c)
    (hj : ∀ i l, a i 0 = a l 0 → a i 1 = a l 1 → a i 2 = a l 2 → i = l)
    (ha : ∀ i, Turns (classPerm j) (a i)) :
    ∃ u : Fin p → Triple, Function.Injective u ∧ ∀ i, Turns t (u i) := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp
    (isConj_iff_cycleType_eq.mpr ((representative_type j).trans hc.symm))
  let v (i : Fin p) : Triple := ⟨a i,fun _ _ h => hi i _ _ h⟩
  have hv : Function.Injective v := by
    intro i l h
    exact hj i l (congrArg (fun x : Triple => x 0) h)
      (congrArg (fun x : Triple => x 1) h) (congrArg (fun x : Triple => x 2) h)
  exact ⟨fun i => g • v i,(MulAction.injective g).comp hv,
    fun i => Turns.move (v:=v i) (ha i) g⟩

end Septic.CurveIndex
