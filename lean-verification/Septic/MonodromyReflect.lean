import Septic.PicardFactor
import Septic.CoverPlace

/-! Записка 53. Полюс дифференциала остаётся полюсом при конечной замене. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}

variable [Algebra M X] [IsScalarTower k M X] [CharZero M] [CharZero X] [IsAlgClosed k]
    {D : Derivation k X X}

theorem reflect_regular (h : CurveField k M) (hX : CurveField k X)
    (hd : d ≠ 0) (hD : D ≠ 0) (he : ∀ t, D (algebraMap M X t) = algebraMap M X (d t))
    (hr : RegularForm D (algebraMap M X a)) : RegularForm d a := by
  intro v hv
  by_cases ha : a = 0
  · rw [ha,map_zero]; exact zero_le'
  letI : FiniteDimensional M X := Pic.finite_curve_extension h hX
  obtain ⟨T,ht,hs⟩ := h.fiber_indices hX hv
  have hn : T.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at hs
    have hh : 0 < finrank M X := finrank_pos
    omega
  obtain ⟨w,hw⟩ := hn
  obtain ⟨hw',hb⟩ := (ht w).mp hw
  have hh := hr.order hw' ((map_ne_zero_iff _ (algebraMap M X).injective).mpr ha)
  have hc := hb.canonical h hX hv hw' hd hD he
  unfold canonicalCoeff at hc
  rw [mul_neg] at hc
  rw [hb.order hv ha] at hh
  have hd' := h.uniformizer_ne hv hv.parameter hd
  by_contra! hlt
  have hl := order_of_pole v (p:=a/d (localParameter v)) (by
    rw [v.map_div]
    exact (one_lt_div₀ (lt_of_le_of_ne zero_le' (val_ne_zero v hd').symm)).mpr hlt)
  rw [order_div v ha hd'] at hl
  have he' := mul_le_mul_of_nonneg_left (show placeOrder v a + 1 ≤
    placeOrder v (d (localParameter v)) by omega) (hb.pos hv).le
  rw [mul_add,mul_one] at he'
  omega

end Septic.Monodromy
