import Septic.ThreeAxes
import Septic.PairProjection

/-! Записка 48, §6. Любая плоскость фактора содержит не более
двух координатных образов. Среди четырёх меток по крайней мере
две остаются вне неё. -/
namespace Septic
open Module Finset
variable {M : Type} [Field M] {W : Submodule M (Label → M)} {S : Finset Label}

def axisVector (M : Type) [Field M] (i : Label) : Label → M := Pi.single i 1

theorem NoShortVector.independent (h : NoShortVector W) (hs : S.card ≤ 3) :
    LinearIndependent M (fun i : S => W.mkQ (axisVector M i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let w := ∑ j : S, c j • axisVector M j
  have hw : W.mkQ w = 0 := by simp only [w,map_sum,map_smul,hc]
  have he := h S hs w ((Submodule.Quotient.mk_eq_zero _).mp hw) (by
    intro l hl
    simp only [w,sum_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_eq_zero fun j _ => by
      have hn : l ≠ (j : Label) := fun e => hl (e.symm ▸ j.property)
      simp [axisVector,Pi.single_eq_of_ne hn])
  have hi := congrFun he (i : Label)
  simp only [w,sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
  rw [Fintype.sum_eq_single i (fun j hj => by
    have hn : (i : Label) ≠ (j : Label) := fun e => hj (Subtype.ext e.symm)
    simp [axisVector,Pi.single_eq_of_ne hn])] at hi
  simpa [axisVector] using hi

theorem NoShortVector.plane (h : NoShortVector W)
    {P : Submodule M ((Label → M) ⧸ W)} (hp : finrank M P ≤ 2)
    (hs : ∀ i ∈ S, W.mkQ (axisVector M i) ∈ P) : S.card ≤ 2 := by
  by_contra! ht
  obtain ⟨T,hl,hc⟩ := exists_subset_card_eq (show 3 ≤ S.card from ht)
  let v (i : T) : P := ⟨_,hs _ (hl i.property)⟩
  have hi : LinearIndependent M v := LinearIndependent.of_comp P.subtype (h.independent hc.le)
  have hh := hi.fintype_card_le_finrank
  rw [Fintype.card_coe,hc] at hh
  omega

theorem NoShortVector.outside (h : NoShortVector W) (hs : 4 ≤ S.card)
    (v : Label → M) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
      W.mkQ (axisVector M i) ∉ LinearMap.range (pairProjection W v) ∧
      W.mkQ (axisVector M j) ∉ LinearMap.range (pairProjection W v) := by
  classical
  let P := LinearMap.range (pairProjection W v)
  let p := fun i => W.mkQ (axisVector M i) ∈ P
  have hp : finrank M P ≤ 2 :=
    (pairProjection W v).finrank_range_le.trans (by simp)
  have ha : (S.filter p).card ≤ 2 := h.plane hp (fun i hi => (mem_filter.mp hi).2)
  have hc := filter_card_add_filter_neg_card_eq_card (s := S) p
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < (S.filter fun i => ¬p i).card by omega)
  exact ⟨i,(mem_filter.mp hi).1,j,(mem_filter.mp hj).1,hij,(mem_filter.mp hi).2,
    (mem_filter.mp hj).2⟩

end Septic
