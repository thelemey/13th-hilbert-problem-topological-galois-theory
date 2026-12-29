import Septic.ParameterSpace
import Septic.LineCoordinate

/-! Записка 50. Две координаты прямой. Линейные зависимости при совпадающем полюсе и без этого условия. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}

noncomputable def unitPole (v w : Valuation M ℤᵐ⁰) : ℕ := if w = v then 1 else 0

theorem single_bound (h : SinglePole F v 1 x) (hw : CurvePlace F w) :
    poleOrder w x ≤ unitPole v w := by
  by_cases he : w = v
  · subst w
    simp [unitPole,poleOrder,h.2.1]
  rw [unitPole,if_neg he,pole_le_iff]
  simpa using h.2.2 w hw he

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M)
include h

theorem shared_dependence (hv : CurvePlace F v)
    (hx : SinglePole F v 1 x) (hy : SinglePole F v 1 y) :
    ¬ LinearIndependent F ![(1:M),x,y] := by
  intro hi
  have hh := h.gap_dimension (D := unitPole v) (T := ∅) (S := {v}) hv (by simp) (by simp)
    (fun w _ hw => if_neg (by simpa using hw)) hi (by
      intro w hw i
      fin_cases i
      · exact le_trans (show poleOrder w (1:M) ≤ 0 by simp [poleOrder,placeOrder]) (Nat.zero_le _)
      · exact single_bound hx hw
      · exact single_bound hy hw)
  simp [unitPole] at hh

theorem product_dependence (hx : LineCoord F x) (hy : LineCoord F y) :
    ¬ LinearIndependent F ![(1:M),y,x,x*y] := by
  intro hi
  obtain ⟨v,hv,ho⟩ := h.pole_exists hx.1
  obtain ⟨w,hw,hp⟩ := h.pole_exists hy.1
  have hf := hx.pole h hv ((order_neg v (show x ≠ 0 from fun e => hx.ne 0 (e.trans (map_zero _).symm))).mp ho)
  have hg := hy.pole h hw ((order_neg w (show y ≠ 0 from fun e => hy.ne 0 (e.trans (map_zero _).symm))).mp hp)
  let S := ({v,w} : Finset (Valuation M ℤᵐ⁰))
  let D := fun z => unitPole v z + unitPole w z
  have ha : ∑ z ∈ S, D z = 2 := by
    simp [D,unitPole,sum_add_distrib,S]
  have hh := h.gap_dimension (D := D) (T := ∅) (S := S) hv (by simp [S]) (by simp)
    (by intro z _ hz; simp only [S,mem_insert,mem_singleton,not_or] at hz
        simp [D,unitPole,hz.1,hz.2]) hi (by
      intro z hz i
      have h₁ := single_bound hf hz
      have h₂ := single_bound hg hz
      fin_cases i
      · exact le_trans (show poleOrder z (1:M) ≤ 0 by simp [poleOrder,placeOrder]) (Nat.zero_le _)
      · exact h₂.trans (Nat.le_add_left _ _)
      · exact h₁.trans (Nat.le_add_right _ _)
      · exact (pole_product z).trans (Nat.add_le_add h₁ h₂))
  simp [ha] at hh

end Septic.Descent
