import Septic.CanonicalDegree

/-! Записки 45–46. Локальный вклад в дивизор ветвления
неотрицателен. На нуле x−a и на полюсе он равен кратности минус один. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {R : Subalgebra F M} {d : Derivation F M M} {π : M}

noncomputable def ramificationTerm (d : Derivation F M M) (x : M) (v : Valuation M ℤᵐ⁰) : ℤ :=
  canonicalCoeff d v + placeOrder v (d x) + 2 * poleOrder v x

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M) (hv : CurvePlace F v)
    (hd : d ≠ 0)
include h hv hd

theorem CurveField.pole_term (hx : placeOrder v x < 0) :
    ramificationTerm d x v = (poleOrder v x : ℤ) - 1 := by
  have he := h.derivative_order hv hv.parameter hd hx.ne
  unfold ramificationTerm canonicalCoeff poleOrder
  omega

theorem CurveField.ramification_nonneg (hx : Transcendental F x) :
    0 ≤ ramificationTerm d x v := by
  rcases le_or_gt (v x) 1 with hh|hh
  · have he := h.uniformizer_bound hv hv.parameter d hh
    have hl := (WithZero.log_le_log (val_ne_zero v (h.derivative_ne hd hx))
      (val_ne_zero v (h.uniformizer_ne hv hv.parameter hd))).mpr he
    unfold ramificationTerm canonicalCoeff placeOrder
    omega
  · have hn := order_of_pole v hh
    rw [h.pole_term hv hd hn]
    unfold poleOrder
    omega

theorem CurveField.finite_term {a : F}
    (ho : 0 < fiberMult v x (algebraMap F M a)) :
    ramificationTerm d x v = (fiberMult v x (algebraMap F M a) : ℤ) - 1 := by
  have he : 0 < placeOrder v (algebraMap F M a - x) := by
    unfold fiberMult at ho
    omega
  have hn : algebraMap F M a - x ≠ 0 := by
    intro hz
    simp [hz,placeOrder] at he
  have hl : v x ≤ 1 := by
    rw [← sub_sub_cancel (algebraMap F M a) x]
    exact v.map_sub_le (hv.2 a) ((order_pos _ hn).mp he).le
  have hh := h.derivative_order hv hv.parameter hd he.ne'
  rw [map_sub,d.map_algebraMap,zero_sub,show placeOrder v (-d x) = placeOrder v (d x) by
    rw [placeOrder,v.map_neg,placeOrder]] at hh
  have hp := order_nonneg _ hl
  unfold ramificationTerm canonicalCoeff poleOrder fiberMult
  omega

end Septic
