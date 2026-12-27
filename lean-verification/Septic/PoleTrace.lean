import Septic.LocalTrace
import Septic.PoleBasis
import Septic.DifferentialOrder

/-! Записка 45. Над единственным полюсом x нормирования всех
сопряжённых равны на M. След не увеличивает полюс. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {K : IntermediateField F M} {a : M}
    {n : ℕ}

theorem over_eq_on_point {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    {w w' : Valuation M Γ} (hw : OverValuation v w) (hw' : OverValuation v w')
    (hx : x ≠ 0) (hn : 0 < n) (ho : placeOrder v x = -(n : ℤ))
    (he : w x = w' x) (a : M) : w a = w' a := by
  by_cases ha : a = 0
  · rw [ha,map_zero,map_zero]
  let b := x ^ placeOrder v a
  have hb : b ≠ 0 := zpow_ne_zero _ hx
  have hh : v (a^n*b) = 1 := by
    apply val_one_of_order (mul_ne_zero (pow_ne_zero _ ha) hb)
    rw [order_mul _ (pow_ne_zero _ ha) hb,show placeOrder v (a^n) = (n:ℤ)*placeOrder v a
      by simpa only [zpow_natCast] using order_zpow v a n]
    unfold b
    rw [order_zpow,ho]
    ring
  have hu : w b = w' b := by
    unfold b
    cases placeOrder v a <;> simp [zpow_negSucc,w.map_inv,w'.map_inv,map_pow,he]
  have h₁ := hw.unit hh
  have h₂ := hw'.unit hh
  rw [map_mul,map_pow,hu] at h₁
  rw [map_mul,map_pow] at h₂
  have h₃ := mul_right_cancel₀ (right_ne_zero_of_mul
    (show w' a ^ n * w' b ≠ 0 from h₂.symm ▸ one_ne_zero)) (h₁.trans h₂.symm)
  exact (pow_left_inj₀ (zero_le' : 0 ≤ w a) zero_le' hn.ne').mp h₃

theorem SinglePole.trace_bound [IsAlgClosed F] [CharZero M]
    (hp : SinglePole F v n x) (hn : 0 < n) (hv : CurvePlace F v) (h : CurveField F M)
    (a : M) : v (localTrace F⟮x⟯ a) ≤ v a := by
  let K := F⟮x⟯
  have hx := hp.transcendental hv hn
  letI := finite_parameter h.fg h.trdeg hx
  obtain ⟨V,hV⟩ := extend_curve_place v (algebraMap M (AlgebraicClosure M))
  have hl : v x⁻¹ < 1 := (order_pos v (inv_ne_zero hp.1)).mp (by rw [inv_order,hp.2.1];omega)
  have he (σ : M →ₐ[K] AlgebraicClosure M) :
      V.valuation (σ a) = V.valuation (algebraMap M (AlgebraicClosure M) a) := by
    have hm : x ∈ K := mem_adjoin_simple_self _ _
    obtain ⟨w,hw,ho,hs⟩ := h.conjugate_place hv hV (inverse_transcendental hx)
      (K.inv_mem hm) hl σ (fun _ => rfl)
    have hh : w = v := by
      by_contra hh
      have hh' := hp.2.2 w hw hh
      have hu := mul_lt_one_of_nonneg_of_lt_one_right hh' (WithZero.zero_le _) hs
      rw [← map_mul,mul_inv_cancel₀ hp.1,map_one] at hu
      exact lt_irrefl _ hu
    subst w
    exact over_eq_on_point ho hV hp.1 hn hp.2.1
      (congrArg V.valuation (σ.commutes (⟨x,hm⟩ : K))) a
  by_cases ha : a = 0
  · simp [ha,localTrace]
  have hu : V.valuation (algebraMap M (AlgebraicClosure M) (localTrace K a)) ≤
      V.valuation (algebraMap M (AlgebraicClosure M) a) := by
    rw [local_trace_sum]
    exact V.valuation.map_sum_le fun σ _ => (he σ).le
  have hh : v (localTrace K a / a) ≤ 1 := by
    apply hV.reflect
    change V.valuation (algebraMap M (AlgebraicClosure M) (localTrace K a / a)) ≤ 1
    rw [map_div₀,V.valuation.map_div]
    exact div_le_one_of_le₀ hu zero_le'
  rw [v.map_div,div_le_one₀ (lt_of_le_of_ne (WithZero.zero_le _) (val_ne_zero v ha).symm)] at hh
  exact hh

end Septic
