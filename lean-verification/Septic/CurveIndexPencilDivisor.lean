import Septic.CurveIndexPencilLayers
import Septic.PriceBundle

/-! Записка 04. §§4, 7. Степень и инвариантность дивизора гиперплоскости. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
open Pic
variable {w : Place k M} {a b : k} {u : Label → k}
open Price
variable (B : PencilLayers k j s)

noncomputable def PencilLayers.hyperplane (v : Valuation M ℤᵐ⁰) : ℤ :=
  if v ∈ B.seven then (if j = 1 then -1 else 3) else
  if v ∈ B.poles then (if j = 1 then 1 else -4) else 0

def pencilDegree (j : ℕ) : ℕ := if j = 1 then 120 else 144

theorem PencilLayers.zero_iff : v ∈ B.seven ↔ CurvePlace k v ∧ v s < 1 := by
  rw [B.seven_mem v,map_zero,zero_sub,v.map_neg]

theorem PencilLayers.separate : Disjoint B.seven B.poles := by
  refine disjoint_left.mpr fun v hv hu => ?_
  exact ((B.poles_mem v).mp hu).2.not_ge (order_nonneg _ ((B.zero_iff).mp hv).2.le)

theorem PencilLayers.support : Support k B.hyperplane (B.seven ∪ B.poles) := by
  constructor
  · intro v hv
    exact (mem_union.mp hv).elim (fun h => (B.zero_iff.mp h).1) (fun h => ((B.poles_mem v).mp h).1)
  intro v hv
  by_contra hn
  simp only [mem_union,not_or] at hn
  exact hv (by simp [PencilLayers.hyperplane,hn])

theorem PencilLayers.degree (hj : j = 1 ∨ j = 2) :
    ∑ v ∈ B.seven ∪ B.poles, B.hyperplane v = (pencilDegree j : ℤ) := by
  have he (v) (hv : v ∈ B.seven) :
      B.hyperplane v = if j = 1 then -1 else 3 := if_pos hv
  have hh (v) (hv : v ∈ B.poles) :
      B.hyperplane v = if j = 1 then 1 else -4 := by
    rw [PencilLayers.hyperplane,if_neg (disjoint_right.mp B.separate hv),if_pos hv]
  rw [sum_union B.separate,sum_congr rfl he,sum_congr rfl hh,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,B.seven_card,B.poles_card]
  rcases hj with rfl|rfl <;> decide

theorem PencilLayers.stable (g : M ≃ₐ[k] M) (hg : g s = s) (w : Point k M) :
    B.hyperplane (translate g w).val = B.hyperplane w.val := by
  have hh : (translate g w).val s = w.val s := congrArg w.val hg
  simp only [PencilLayers.hyperplane,B.zero_iff,B.poles_mem,placeOrder,hh,
    (translate g w).property,w.property,true_and]

end Septic.CurveIndex
