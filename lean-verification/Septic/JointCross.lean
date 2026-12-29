import Septic.SharedCross

/-! Записка 50. Одновременная нумерация с действием A₇ исключает совпадение даже четырёх меток при разных рангах. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {x : Label → M}
open Quarter MulAction

def JointAction (k : Type) [Field k] [Algebra k M] (x t : Label → M) : Prop :=
  ∀ g : A7, ∃ σ : M ≃ₐ[k] M, (∀ i, σ (x i) = x (g • i)) ∧ ∀ i, σ (t i) = t (g • i)

theorem JointAction.transfer (h : JointAction k x t) {i j l m : Label}
    (hi : i ≠ j) (hl : i ≠ l) (hm : i ≠ m) (hj : j ≠ l) (hn : j ≠ m) (ho : l ≠ m)
    (he : cross x i j l m = cross t i j l m)
    (a : Label) (ha : a ≠ 0) (hb : a ≠ 1) (hc : a ≠ 2) :
    normalized x a = normalized t a := by
  let v : Fin 4 ↪ Label := ⟨![i,j,l,m],by
    intro b c hh
    fin_cases b <;> fin_cases c <;> simp_all⟩
  let w : Fin 4 ↪ Label := ⟨![a,0,1,2],by
    intro b c hh
    fin_cases b <;> fin_cases c <;> simp_all⟩
  letI : IsMultiplyPretransitive A7 Label (Nat.card Label - 2) :=
    AlternatingGroup.isMultiplyPretransitive Label
  letI : IsMultiplyPretransitive A7 Label 4 :=
    isMultiplyPretransitive_of_le (n := Nat.card Label - 2) (by simp [Label]) (Nat.sub_le _ _)
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq A7 v w
  have hv (r) : g • v r = w r := DFunLike.congr_fun hg r
  obtain ⟨σ,hx,ht⟩ := h g
  change cross x (v 0) (v 1) (v 2) (v 3) = cross t (v 0) (v 1) (v 2) (v 3) at he
  have hh := congrArg σ he
  simp only [cross,map_div₀,map_mul,map_sub,hx,ht,hv] at hh
  exact hh

theorem JointAction.no_four (h : JointAction k x t)
    (hx : Function.Injective x) (ht : Function.Injective t)
    (hr : crossRank k x ≠ crossRank k t) (hu : ProjectivePair t u)
    (f : Frame M) : (matched f x u).card ≤ 3 := by
  by_contra! hh
  obtain ⟨s,hsub,hc⟩ := exists_subset_card_eq (show 4 ≤ (matched f x u).card from hh)
  obtain ⟨i,j,l,m,h₁,h₂,h₃,h₄,h₅,h₆,rfl⟩ := card_eq_four.mp hc
  have hm (n) (hn : n ∈ ({i,j,l,m} : Finset Label)) := mem_matched.mp (hsub hn)
  have he := cross_on (hm i (by simp)) (hm j (by simp)) (hm l (by simp)) (hm m (by simp))
  obtain ⟨a,b,c,d,hd,hg⟩ := hu
  let G : Frame M := ⟨a,b,c,d,hd⟩
  have hg' (n) : Matches G (t n) (u n) := hg n
  have he' := he.symm.trans (cross_on (hg' i) (hg' j) (hg' l) (hg' m))
  apply hr
  have hn : normalized x = normalized t := by
    funext r
    by_cases ha : r = 0
    · simp [normalized,cross,ha]
    by_cases hb : r = 1
    · have h₇ (v : Label → M) (hv : Function.Injective v) : normalized v 1 = 1 := by
        unfold normalized cross
        rw [mul_comm (v 1-v 0),div_self (mul_ne_zero (sub_ne_zero.mpr (hv.ne (by decide)))
          (sub_ne_zero.mpr (hv.ne (by decide))))]
      rw [hb,h₇ x hx,h₇ t ht]
    by_cases hc : r = 2
    · simp [normalized,cross,hc]
    exact h.transfer h₁ h₂ h₃ h₄ h₅ h₆ he' r ha hb hc
  unfold crossRank crossField
  rw [hn]

end Septic.Descent
