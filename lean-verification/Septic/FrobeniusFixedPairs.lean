import Septic.FrobeniusPair
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Записка 54. §4. Подсчёт неподвижных и обращённых упорядоченных пар. -/
namespace Septic.Frobenius
open Finset Equiv MulAction Subgroup
open scoped Classical
variable {p : Perm Label}

noncomputable def numFix (p : Perm Label) := Fintype.card (Function.fixedPoints p)

noncomputable def fixedOrdered (p : Perm Label) :
    fixedBy Ordered p ≃ (Fin 2 ↪ Function.fixedPoints p) where
  toFun x :=
    { toFun := fun i => ⟨x.val i,DFunLike.congr_fun (mem_fixedBy.mp x.property) i⟩
      inj' := fun _ _ he => x.val.injective (congrArg Subtype.val he) }
  invFun x := ⟨x.trans (Function.Embedding.subtype _), mem_fixedBy.mpr
    (DFunLike.ext _ _ fun i => (x i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fixed_ordered (p : Perm Label) :
    Fintype.card (fixedBy Ordered p) = numFix p * (numFix p - 1) := by
  rw [Fintype.card_congr (fixedOrdered p),Fintype.card_embedding_eq,Fintype.card_fin,
    Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_zero,
    Nat.sub_zero,mul_one,mul_comm]
  rfl

def Reversed (p : Perm Label) (x : Ordered) := p (x 0) = x 1 ∧ p (x 1) = x 0

abbrev swappedSet (p : Perm Label) := {i : Function.fixedPoints (p^2 : Perm Label) // p i.val ≠ i.val}

noncomputable def fixedTwice (p : Perm Label) :
    {i : Function.fixedPoints (p^2 : Perm Label) // p i.val = i.val} ≃
      Function.fixedPoints p where
  toFun i := ⟨i.val.val,i.property⟩
  invFun i := ⟨⟨i.val,show (p^2) i.val = i.val by
    simp only [sq,Perm.mul_apply,show p i.val = i.val from i.property]⟩,i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def reversedEquiv (p : Perm Label) :
    {x : Ordered // Reversed p x} ≃ swappedSet p where
  toFun x := ⟨⟨x.val 0,show (p^2) (x.val 0) = x.val 0 by
    rw [sq,Perm.mul_apply,x.property.1,x.property.2]⟩,
    fun he => (by decide : (1:Fin 2) ≠ 0) (x.val.injective (x.property.1.symm.trans he))⟩
  invFun x := by
    let i := x.val.val
    have hn : p i ≠ i := x.property
    have he : p (p i) = i := by
      change (p * p) i = i
      rw [← sq]
      exact x.val.property
    refine ⟨⟨![i,p i],?_⟩,rfl,he⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (hn hab) | exact False.elim (hn hab.symm)
  left_inv x := by
    apply Subtype.ext
    apply DFunLike.ext
    intro i
    fin_cases i
    · rfl
    · exact x.property.1
  right_inv _ := rfl

theorem fixed_reversed (p : Perm Label) :
    Fintype.card {x : Ordered // Reversed p x} = numFix (p^2) - numFix p := by
  rw [Fintype.card_congr (reversedEquiv p)]
  unfold swappedSet
  rw [Fintype.card_subtype_compl,Fintype.card_congr (fixedTwice p)]
  rfl

end Septic.Frobenius
