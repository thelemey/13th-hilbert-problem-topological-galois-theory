import Septic.QuarticMotionOrderLayers
import Mathlib.RingTheory.Filtration

/-! Записка 62. §9. Совпадение кратности и порядка ряда при обратимости линейной части. -/
namespace Septic.QuarticMotion
open MvPowerSeries
open scoped Classical ENat
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {τ : R →ₐ[k] MvPowerSeries (Fin 3) k} {e : R →ₐ[k] k}
  {l : MvPolynomial (Fin 3) k →ₐ[k] R} {n : ℕ} {a b : R}

theorem FirstOrderChart.order_iff (h : FirstOrderChart e τ l) :
    a ∈ RingHom.ker e ^ n ↔ n ≤ (τ a).order := by
  refine ⟨fun ha => (h.layer ha).1,?_⟩
  induction n with
  | zero =>
    intro _
    rw [pow_zero,Ideal.one_eq_top]
    trivial
  | succ n ih =>
    intro he
    have hh : (n : ℕ∞) < (τ a).order := lt_of_lt_of_le (by exact_mod_cast n.lt_succ_self) he
    have hz : piece n (τ a) = 0 := by
      apply MvPolynomial.coe_injective (Fin 3) k
      rw [piece_coe,MvPolynomial.coe_zero]
      exact homogeneousComponent_of_lt_order_eq_zero hh
    simpa only [hz,map_zero,sub_zero] using (h.layer (ih hh.le)).2

theorem FirstOrderChart.exact (h : FirstOrderChart e τ l)
    (ha : a ∈ RingHom.ker e ^ n) (hb : a ∉ RingHom.ker e ^ (n + 1)) :
    (τ a).order = n := by
  have hh := (h.layer ha).1
  apply le_antisymm _ hh
  by_contra! hlt
  apply hb
  have he : piece n (τ a) = 0 := by
    apply MvPolynomial.coe_injective (Fin 3) k
    rw [piece_coe,MvPolynomial.coe_zero]
    exact homogeneousComponent_of_lt_order_eq_zero hlt
  simpa only [he,map_zero,sub_zero] using (h.layer ha).2

theorem FirstOrderChart.injective [IsDomain R] [IsNoetherianRing R]
    (h : FirstOrderChart e τ l) : Function.Injective τ := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have ha : x ∈ ⨅ n : ℕ, RingHom.ker e ^ n := by
    apply Ideal.mem_iInf.mpr
    intro n
    rw [h.order_iff,hx,order_zero]
    exact le_top
  rwa [Ideal.iInf_pow_eq_bot_of_isDomain (I:=RingHom.ker e) (RingHom.ker_ne_top e),Ideal.mem_bot] at ha

end Septic.QuarticMotion
