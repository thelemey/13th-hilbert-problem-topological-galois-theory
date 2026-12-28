import Septic.EvenQuartic
import Septic.RankThreeArrows

/-! Записка 48, формулы (1) и (4). Нормировка в двух критических
точках и контроль знаменателей на семи метках. -/
namespace Septic.Diagram
variable {M : Type} [Field M] {P Q : Row M} {u v s d w z : M}
variable {A : Form M} {x t : Label → M} {p q : M}

theorem square_coordinates [CharZero M] (h : DiagramAt x t A) (hs : SmoothDiagram A)
    (hc : CriticalPairData (chart A) p q) (hp : p ≠ q)
    (hd : CriticalPairData (chart (transpose A)) u v) (hu : u ≠ v)
    (he : s^2 = -quad (leftCoeffs A p) v / quad (leftCoeffs A p) u) :
    SquareCoordinates (leftCoeffs A p) (leftCoeffs A q) u v s
      (quad (leftCoeffs A p) u * quad (leftCoeffs A q) v /
      (quad (leftCoeffs A p) v * quad (leftCoeffs A q) u)) := by
  have hP := (h.columns hc).unramified hs (sub_ne_zero.mpr hp) hc.left hc.right
  have hQ := (h.columns hc).swap.unramified hs (sub_ne_zero.mpr hp.symm) hc.right hc.left
  have ha := (h.relation hd p).nonzero hu hP
  have hb := (h.relation hd p).swap.nonzero hu.symm hP
  have hc' := (h.relation hd q).nonzero hu hQ
  refine ⟨h.relation hd p,h.relation hd q,hu,?_,ha,hc',?_,?_⟩
  · intro hz
    apply div_ne_zero (neg_ne_zero.mpr hb) ha
    rw [← he,hz];norm_num
  · rw [he];field_simp
  · rw [he];field_simp

theorem SquareCoordinates.values (h : SquareCoordinates P Q u v s d)
    (hw : w ≠ v) (hn : quad Q w ≠ 0) (he : quad Q w*z = quad P w) :
    let y := fractional s (-s*u) 1 (-v) w
    1*w+(-v) ≠ 0 ∧ 1-d*y^2 ≠ 0 ∧
    (1-y^2)/(1-d*y^2) = (quad Q u/quad P u)*z := by
  have hy : fractional s (-s*u) 1 (-v) w = s*(w-u)/(w-v) := by
    unfold fractional
    rw [show s*w+-s*u=s*(w-u) by ring,one_mul,sub_eq_add_neg w v]
  have hv := sub_ne_zero.mpr hw
  have hn' := sub_ne_zero.mpr h.distinct
  have ha := h.a
  have hc := h.c
  have h1 : (w-v)^2*quad P u*(1-(s*(w-u)/(w-v))^2) = (u-v)^2 * quad P w := by
    rw [h.top];field_simp
  have h2 : (w-v)^2*quad Q u*(1-d*(s*(w-u)/(w-v))^2) = (u-v)^2 * quad Q w := by
    rw [h.bottom];field_simp
  have hb := right_ne_zero_of_mul (show (w-v)^2*quad Q u*(1-d*(s*(w-u)/(w-v))^2) ≠ 0
    by rw [h2];exact mul_ne_zero (pow_ne_zero 2 hn') hn)
  dsimp only
  rw [hy]
  refine ⟨by simpa [sub_eq_add_neg] using hv,hb,?_⟩
  rw [div_mul_eq_mul_div,div_eq_div_iff hb ha]
  apply mul_left_cancel₀ (pow_ne_zero 2 hv)
  linear_combination h1 - z*h2 - (u-v)^2*he

end Septic.Diagram
