import Septic.AffineCenter

/-! Записка 49, §7. Дивизор вертикальной прямой с учётом совпадения двух точек. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {p : F} {x y : M} {v : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine Diagram Deformation Twist InvariantForm Cubic
variable {o w : Place F M} {a b : F}

theorem Center.more (hc : Center x y o w a b) (h : Chart p x y o) :
    placeOrder w.val (y+algebraMap F M b) < placeOrder w.val (x-algebraMap F M a) := by
  rw [placeOrder,placeOrder,neg_lt_neg_iff,
    WithZero.log_lt_log (val_ne_zero _ (h.shiftX a).1) (val_ne_zero _ (h.shiftY b).1)]
  exact hc.strict

theorem Center.positive (hc : Center x y o w a b) (h : Chart p x y o) :
    0 < placeOrder w.val (x-algebraMap F M a) := (order_pos _ (h.shiftX a).1).mpr hc.fst

theorem Center.distinct (hc : Center x y o w a b) : w.val ≠ o.val :=
  fun he => hc.finite (Subtype.ext he)

theorem Chart.vertical_le {u : Place F M} (h : Chart p x y o)
    (hi : Center x y o w a b) (hj : Center x y o u a (-b)) (hv : CurvePlace F v) :
    (pairDiv w o + pairDiv u o : Div0 F M).val v ≤ placeOrder v (x-algebraMap F M a) := by
  change atom w v - atom o v + (atom u v - atom o v) ≤ _
  by_cases ho : v = o.val
  · subst v
    rw [(h.shiftX a).2.1]
    simp [atom,hi.distinct.symm,hj.distinct.symm]
  simp only [atom,if_neg ho,sub_zero]
  split_ifs with hw hu hu
  · subst v
    have hu' := hj.snd
    rw [← hu,map_neg,sub_neg_eq_add] at hu'
    have ht := (order_pos _ (h.shiftY b).1).mpr hu'
    have := hi.more h
    omega
  · subst v
    have := hi.positive h
    omega
  · subst v
    have := hj.positive h
    omega
  rw [add_zero]
  exact order_nonneg _ ((h.shiftX a).2.2 v hv ho)

variable [CharZero M] [IsAlgClosed F]

theorem Chart.vertical_orders {u : Place F M} (h : Chart p x y o)
    (hi : Center x y o w a b) (hj : Center x y o u a (-b)) (hv : CurvePlace F v) :
    placeOrder v (x-algebraMap F M a) = atom w v - atom o v + (atom u v - atom o v) :=
  (orders_eq h.toModelField.quadratic.1 _ (fun _ => h.vertical_le hi hj) hv).symm

theorem Chart.vertical {u : Place F M} (h : Chart p x y o)
    (hi : Center x y o w a b) (hj : Center x y o u a (-b)) :
    pairClass w o + pairClass u o = 0 := by
  rw [pairClass,pairClass,← map_add]
  exact principal_of_le h.toModelField.quadratic.1 _ (h.shiftX a).1 (fun _ => h.vertical_le hi hj)

theorem Chart.centers_unique {u : Place F M} [CharZero F] (h : Chart p x y o)
    (ha : OnModel p a b) (hi : w.val (x-algebraMap F M a) < 1)
    (hi' : w.val (y-algebraMap F M b) < 1) (hj : Center x y o u a b) : w = u := by
  have hn : OnModel p a (-b) := by unfold OnModel; rw [neg_sq]; exact ha
  obtain ⟨r,hr⟩ := h.center hn
  have hp := (order_pos _ (h.shiftX a).1).mpr hi
  rw [h.vertical_orders hj hr w.property] at hp
  by_contra he
  have h₀ : w.val ≠ u.val := fun h => he (Subtype.ext h)
  have he' : w.val ≠ r.val := by
    intro ht
    have hb := hr.snd
    rw [← ht] at hb
    have heq := residue_unique hi' hb
    have ht' := (order_pos _ (h.shiftY b).1).mpr (by
      rw [map_neg,sub_neg_eq_add] at hb
      exact hb)
    have hlt := hr.more h
    rw [← heq,← ht,h.vertical_orders hj hr w.property] at hlt
    simp only [atom,if_neg h₀] at hlt
    split_ifs at hlt <;> omega
  simp only [atom,if_neg h₀,if_neg he'] at hp
  split_ifs at hp <;> omega

end Septic.Pic
