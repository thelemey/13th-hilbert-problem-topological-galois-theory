import Septic.LogarithmicForm
import Septic.RateValuation

/-! Записка 49, §7. Регулярность дифференциала dx/y
на произвольном поле кривой с точкой короткой модели. -/
namespace Septic.InvariantForm
open WeierstrassCurve Affine
open scoped Classical
open scoped WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M] [CharZero M]
    {d : Derivation F M M} {x y u : M} {v : Valuation M ℤᵐ⁰}

theorem at_pole [IsAlgClosed F] (h : CurveField F M) (hd : d ≠ 0)
    (hv : CurvePlace F v) (hx : 1 < v x) (hy : y ≠ 0)
    (he : 2*placeOrder v y = 3*placeOrder v x) :
    v (d x/y) ≤ v (d (localParameter v)) := by
  have hn := order_of_pole v hx
  have hh := h.derivative_order hv hv.parameter hd hn.ne
  have h₀ := h.derivative_ne hd (hv.transcendental hn.ne)
  have h₁ := h.uniformizer_ne hv hv.parameter hd
  have hu : v (d x/y / d (localParameter v)) ≤ 1 := by
    by_contra! h'
    have hz := order_of_pole _ h'
    rw [order_div _ (div_ne_zero h₀ hy) h₁,order_div _ h₀ hy] at hz
    omega
  rw [v.map_div,div_le_one₀ (lt_of_le_of_ne zero_le' (val_ne_zero v h₁).symm)] at hu
  exact hu

theorem regular_speed [IsAlgClosed F] (h : CurveField F M) (hd : d ≠ 0)
    (hu : ∀ v, CurvePlace F v → v u = 1 ∧ v (u+1) = 1)
    (he : y^2 = x^3+3*u*x+2*u) (hr : Speed d (3*u) x y (d x/y)) :
    RegularForm d (d x/y) := by
  intro v hv
  obtain ⟨hu₀,hu₁⟩ := hu v hv
  by_cases hy : y = 0
  · rw [hy,div_zero,map_zero]; exact zero_le'
  rcases le_or_gt (v x) 1 with hx|hx
  · rcases le_or_gt 1 (v y) with hh|hh
    · rw [v.map_div]
      exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hh)).mpr
        ((h.uniformizer_bound hv hv.parameter d hx).trans (le_mul_of_one_le_right zero_le' hh))
    have h₁ := speed_unit hv hu₀ hu₁ hx hh he
    have h₂ : v (2:M) ≤ 1 := by simpa only [map_ofNat] using hv.2 (2:F)
    have hh' := val_mul_bound h₂ (h.uniformizer_bound hv hv.parameter d hh.le)
    rw [hr.second,map_mul,h₁,one_mul] at hh'
    exact hh'
  exact at_pole h hd hv hx hy (speed_pole hv hu₀.le hx hy he)

open Twist

theorem regular_model [IsAlgClosed F] [CharZero F] (h : CurveField F M) (hd : d ≠ 0)
    {p : F} (hp : p ≠ 0) (hp' : p ≠ 1728) (P : ((model p).baseChange M).toAffine.Point) :
    RegularForm d (rate d P) := by
  cases P with
  | zero =>
    intro v hv
    change v 0 ≤ _
    rw [map_zero]; exact zero_le'
  | @some x y ht =>
    let t := p/(1728-p)
    let u := algebraMap F M t
    have hc (v : Valuation M ℤᵐ⁰) (hv : CurvePlace F v) (a : F) (ha : a ≠ 0) :
        v (algebraMap F M a) = 1 :=
      val_one_of_order ((map_ne_zero_iff _ (algebraMap F M).injective).mpr ha) (hv.constant_order _)
    have hu : ∀ v, CurvePlace F v → v u = 1 ∧ v (u+1) = 1 := by
      intro v hv
      have hh := sub_ne_zero.mpr hp'.symm
      refine ⟨hc v hv t (div_ne_zero hp hh),?_⟩
      unfold u
      rw [← map_one (algebraMap F M),← map_add]
      apply hc v hv
      rw [show t = p/(1728-p) from rfl,div_add_one hh]
      exact div_ne_zero (by ring_nf; norm_num) hh
    have hh := fixed_model d p
    obtain ⟨he,hn⟩ := hh.formula ht
    have hr := speed d hh.a4 hh.a6 he hn
    simp only [model,short,baseChange,WeierstrassCurve.map,map_mul,map_ofNat] at he hr
    exact regular_speed h hd hu he hr

end Septic.InvariantForm
