import Septic.VerticalDivisor

/-! Записка 49, §7. Дивизор невертикальной прямой с повторениями для касательных и точек перегиба. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {p : F} {x y : M} {v : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine Diagram Deformation Twist InvariantForm Cubic
variable {o w : Place F M} {a b : F}
variable {s t c d e f : F} {u r : Place F M}

local notation "j" => algebraMap F M
local notation "L" => (j s*x+j t)

theorem Center.line_order (hc : Center x y o w a b) (h : Chart p x y o) (hb : b = s*a+t) :
    placeOrder w.val (y+L) < placeOrder w.val (x-j a) := by
  have he : w.val (y+L) = w.val (y+j b) := by
    apply w.val.map_eq_of_sub_lt
    rw [show y+L-(y+j b) = j s*(x-j a) by rw [hb,map_add,map_mul];ring]
    exact (val_mul_bound (w.property.2 _) le_rfl).trans_lt hc.strict
  rw [placeOrder,he]
  exact hc.more h

theorem Chart.chord_le (h : Chart p x y o)
    (hi : Center x y o w a b) (hj : Center x y o u c d) (hk : Center x y o r e f)
    (hb : b = s*a+t) (hd : d = s*c+t) (hf : f = s*e+t)
    (he : (y-L)*(y+L) = (x-j a)*(x-j c)*(x-j e)) (hv : CurvePlace F v) :
    (pairDiv w o + pairDiv u o + pairDiv r o : Div0 F M).val v ≤ placeOrder v (y-L) := by
  change atom w v - atom o v + (atom u v - atom o v) + (atom r v - atom o v) ≤ _
  by_cases ho : v = o.val
  · subst v
    rw [(h.line s t).2.1]
    simp [atom,hi.distinct.symm,hj.distinct.symm,hk.distinct.symm]
  have hx (a : F) := order_nonneg _ ((h.shiftX a).2.2 v hv ho)
  have hn := mul_ne_zero (mul_ne_zero (h.shiftX a).1 (h.shiftX c).1) (h.shiftX e).1
  have hy : y+L ≠ 0 := right_ne_zero_of_mul (he.symm ▸ hn)
  have hu := congrArg (placeOrder v) he
  rw [order_mul _ (h.line s t).1 hy,order_mul _ (mul_ne_zero (h.shiftX a).1
    (h.shiftX c).1) (h.shiftX e).1,order_mul _ (h.shiftX a).1 (h.shiftX c).1] at hu
  have hz : 0 ≤ placeOrder v (y+L) := order_nonneg _ (v.map_add_le
    (h.yPole.2.2 v hv ho) (v.map_add_le (val_mul_bound (hv.2 _) (h.xPole.2.2 v hv ho)) (hv.2 _)))
  have ht := order_nonneg _ ((h.line s t).2.2 v hv ho)
  have hl {w : Place F M} {a b : F} (hc : Center x y o w a b) (hb : b = s*a+t) :
      atom w v ≤ placeOrder v (x-j a) ∧
        (atom w v = 0 ∨ atom w v + placeOrder v (y+L) ≤ placeOrder v (x-j a)) := by
    unfold atom
    split
    · rename_i h'
      have hi' := hc.line_order h hb
      rw [← h'] at hi'
      omega
    exact ⟨hx _,Or.inl rfl⟩
  have := hl hi hb
  have := hl hj hd
  have := hl hk hf
  rw [show atom o v = 0 by simp [atom,ho]]
  omega

theorem Chart.chord [CharZero M] [IsAlgClosed F] (h : Chart p x y o)
    (hi : Center x y o w a b) (hj : Center x y o u c d) (hk : Center x y o r e f)
    (hb : b = s*a+t) (hd : d = s*c+t) (hf : f = s*e+t)
    (he : (y-L)*(y+L) = (x-j a)*(x-j c)*(x-j e)) :
    pairClass w o + pairClass u o + pairClass r o = 0 := by
  rw [pairClass,pairClass,pairClass,← map_add,← map_add]
  exact principal_of_le h.toModelField.quadratic.1 _ (h.line s t).1
    (fun _ => h.chord_le hi hj hk hb hd hf he)

end Septic.Pic
