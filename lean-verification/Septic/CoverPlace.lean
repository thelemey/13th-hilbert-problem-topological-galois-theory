import Septic.CoverDegree

/-! Записка 49, §7. Сумма кратностей над местом и локальная формула для канонического дивизора. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}
    {K : Type} [Field K] [Algebra F K] [Algebra M K] [IsScalarTower F M K]
    {w : Valuation K ℤᵐ⁰} {D : Derivation F K K}

open Module

variable [CharZero M] [CharZero K] [IsAlgClosed F] (h : CurveField F M)
    (hK : CurveField F K)
include h hK

theorem CurveField.fiber_indices (hv : CurvePlace F v) :
    ∃ T : Finset (Valuation K ℤᵐ⁰),
      (∀ w, w ∈ T ↔ CurvePlace F w ∧ AbovePlace v w) ∧
      ∑ w ∈ T, ramIndex v w = (finrank M K:ℤ) := by
  let j := IsScalarTower.toAlgHom F M K
  obtain ⟨n,hn,x,hp⟩ := (h.gap_bound hv).some_pole
  have hx := hp.transcendental hv hn
  have hx' : Transcendental F (algebraMap M K x) := fun h =>
    hx ((isAlgebraic_algHom_iff j j.injective).mp h)
  obtain ⟨T,ht,he⟩ := pole_divisor hx' (finite_parameter hK.fg hK.trdeg hx')
  have hh (w) : w ∈ T ↔ CurvePlace F w ∧ AbovePlace v w := by
    rw [ht]
    refine and_congr_right fun hw => ⟨fun ho => ?_,fun ha => ?_⟩
    · obtain ⟨u,hu,hu'⟩ := h.restrict_place hK j hw
      have hu'' : u = v := by
        by_contra hn'
        exact (order_nonneg _ (show w (algebraMap M K x) ≤ 1 from
          hu'.integral _ (hp.2.2 u hu hn'))).not_gt ho
      subst u
      exact hu'
    rw [ha.order hv hp.1,hp.2.1]
    exact mul_neg_of_pos_of_neg (ha.pos hv) (by omega)
  refine ⟨T,hh,?_⟩
  have hs (w) (hw : w ∈ T) : placeOrder w (algebraMap M K x) = ramIndex v w * -(n:ℤ) :=
    (((hh w).mp hw).2.order hv hp.1).trans (by rw [hp.2.1])
  rw [sum_congr rfl hs,← sum_mul,parameter_degree_mul,hp.degree hv hn h,Nat.cast_mul] at he
  exact mul_right_cancel₀ (show -(n:ℤ) ≠ 0 by omega) (he.trans (by ring))

omit [IsScalarTower F M K] in
theorem AbovePlace.canonical (hv : CurvePlace F v) (hw : CurvePlace F w)
    (ha : AbovePlace v w) (hd : d ≠ 0) (hD : D ≠ 0)
    (he : ∀ t, D (algebraMap M K t) = algebraMap M K (d t)) :
    canonicalCoeff D w = ramIndex v w * canonicalCoeff d v + (ramIndex v w - 1) := by
  have hn := h.uniformizer_ne hv hv.parameter hd
  have ht := hK.derivative_order hw hw.parameter hD
    (x := algebraMap M K (localParameter v)) (ha.pos hv).ne'
  rw [he,ha.order hv hn] at ht
  change _ - _ = ramIndex v w - 1 at ht
  unfold canonicalCoeff
  linear_combination ht

end Septic
