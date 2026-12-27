import Septic.DiagramJets
import Septic.JetNewton

/-! Записка 47. Над кольцом первых струй один шаг Ньютона
поднимает простой корень. Обратимость проверяется в скалярной части. -/
namespace Septic.Diagram
open Polynomial TrivSqZeroExt
variable {R : Type} [CommRing R]

theorem square_zero {h : Tangent R} (hh : h.fst = 0) : h^2 = 0 := by
  rw [pow_two]
  apply TrivSqZeroExt.ext <;> simp [hh]

theorem scalar_eval (p : Polynomial (Tangent R)) (x : Tangent R) :
    (p.eval x).fst = (p.map (scalarPart R)).eval x.fst := by
  exact ((eval_map (scalarPart R) (scalarPart R x)).trans (eval₂_at_apply _ _)).symm

theorem scalar_derivative (p : Polynomial (Tangent R)) (x : Tangent R) :
    (p.derivative.eval x).fst = (p.map (scalarPart R)).derivative.eval x.fst := by
  rw [scalar_eval,derivative_map]

theorem jet_unique (p : Polynomial (Tangent R)) {x y : Tangent R}
    (hx : p.eval x = 0) (hy : p.eval y = 0) (he : x.fst = y.fst)
    (hd : IsUnit ((p.map (scalarPart R)).derivative.eval x.fst)) : x = y := by
  have hh : IsUnit (p.derivative.eval x) :=
    isUnit_iff_isUnit_fst.mpr ((scalar_derivative p x).symm ▸ hd)
  have hz : (y-x).fst = 0 := by rw [fst_sub,he,sub_self]
  obtain ⟨b,hb⟩ := quadratic_remainder p x (y-x)
  rw [add_sub_cancel,hy,hx,square_zero hz,mul_zero,add_zero,zero_add] at hb
  apply Eq.symm
  exact sub_eq_zero.mp (hh.mul_left_cancel (hb.symm.trans (mul_zero _).symm))

theorem jet_newton (p : Polynomial (Tangent R)) {z : R}
    (hz : (p.map (scalarPart R)).eval z = 0)
    (hd : IsUnit ((p.map (scalarPart R)).derivative.eval z)) :
    ∃ x : Tangent R, x.fst = z ∧ p.eval x = 0 := by
  let a : Tangent R := inl z
  have he : a.fst = z := rfl
  have hu : (p.eval a).fst = 0 := by rw [scalar_eval,he,hz]
  have hh : IsUnit (p.derivative.eval a) := by
    rw [isUnit_iff_isUnit_fst,scalar_derivative,he]
    exact hd
  obtain ⟨v,hv⟩ := hh.exists_right_inv
  let h := -(v * p.eval a)
  have hf : h.fst = 0 := by simp [h,hu]
  refine ⟨a+h,by rw [fst_add,he,hf,add_zero],?_⟩
  obtain ⟨b,hb⟩ := quadratic_remainder p a h
  rw [hb,square_zero hf,mul_zero,add_zero,show h = -(v * p.eval a) from rfl,
    mul_neg,← mul_assoc,hv,one_mul,add_neg_cancel]

end Septic.Diagram
