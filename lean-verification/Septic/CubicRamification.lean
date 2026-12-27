import Septic.CubicOrders

/-! Записка 47. Над каждым простым корнем кубики есть место
с положительным вкладом в ветвление. -/
namespace Septic.Diagram
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {s a b c : F} {v : Valuation M ℤᵐ⁰}

def AboveValue (F : Type) [Field F] [Algebra F M] (x : M) (a : F) (v : Valuation M ℤᵐ⁰) :=
  CurvePlace F v ∧ v (layerValue x a) < 1

theorem AboveValue.integral (h : AboveValue F x a v) : v x ≤ 1 := by
  have he := v.map_sub_le (h.1.2 a) h.2.le
  rwa [layerValue,sub_sub_cancel] at he

theorem AboveValue.other (ha : AboveValue F x a v) (hb : a ≠ b) :
    v (layerValue x b) = 1 := by
  have he := (algebraMap F M).injective.ne hb.symm
  have hu : v (algebraMap F M b - algebraMap F M a) = 1 := by
    refine le_antisymm (v.map_sub_le (ha.1.2 _) (ha.1.2 _)) (le_of_not_gt fun hl => ?_)
    have ho := (order_pos v (sub_ne_zero.mpr he)).mpr hl
    rw [← map_sub,ha.1.constant_order] at ho
    exact lt_irrefl _ ho
  have hs : v (layerValue x a) < v (algebraMap F M b - algebraMap F M a) := hu.symm ▸ ha.2
  rw [← hu]
  apply v.map_eq_of_sub_lt
  rw [layerValue,sub_sub_sub_cancel_left]
  exact hs

theorem AboveValue.different {w : Valuation M ℤᵐ⁰} (ha : AboveValue F x a v)
    (hb : AboveValue F x b w) (hne : a ≠ b) : v ≠ w := by
  rintro rfl
  exact hb.2.ne (ha.other hne)

theorem CubicCover.ramifies [CharZero M] [IsAlgClosed F] (h : CubicCover x y s a b c)
    (hc : CurveField F M) {d : Derivation F M M} (hd : d ≠ 0) :
    ∃ v, AboveValue F x a v ∧ 1 ≤ ramificationTerm d x v := by
  obtain ⟨S,hS,he⟩ := hc.layer h.parameter a
  letI := finite_parameter hc.fg hc.trdeg h.parameter
  have hn : 0 < Module.finrank F⟮x⟯ M := Module.finrank_pos
  have hs : S.Nonempty := by
    by_contra hse
    rw [not_nonempty_iff_eq_empty.mp hse,sum_empty] at he
    omega
  obtain ⟨w,hw⟩ := hs
  have ha : AboveValue F x a w := (hS w).mp hw
  have ho := h.orders ha.1
  rw [order_of_unit _ (ha.other h.ab),order_of_unit _ (ha.other h.ac)] at ho
  have hm := (order_pos w (h.factor_ne a)).mpr ha.2
  have h2 : 2 ≤ fiberMult w x (algebraMap F M a) := by
    unfold fiberMult
    unfold layerValue at hm ho
    omega
  refine ⟨w,ha,?_⟩
  rw [hc.finite_term ha.1 hd (a := a) (by omega)]
  omega

end Septic.Diagram
