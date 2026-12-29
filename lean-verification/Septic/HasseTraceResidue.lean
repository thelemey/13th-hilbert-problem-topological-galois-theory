import Septic.HasseTraceWeights

/-! Записка 55. §6. След с весом выделяет вычет выбранного вложения. Степень расширения не обязана быть обратимой в поле вычетов. -/
namespace Septic.HasseWitt
open IsLocalRing
variable {A k Ω : Type} [Field A] [Field k] [Field Ω] [Algebra A Ω]
    {V : ValuationSubring Ω} [Algebra k (Resid V)]
open Finset
open scoped Classical
variable {L : Type} [Field L] [Algebra A L] [FiniteDimensional A L]
    (j : L →ₐ[A] Ω) {x y z w : L} {r : Resid V}
variable [IsAlgClosed Ω] [Algebra.IsSeparable A L] (hz : Isolates V j z)

include hz

theorem weighted_trace (hw : Reduces V (j w) r)
    (hi : ∀ σ : L →ₐ[A] Ω, ∃ t, Reduces V (σ w) t) :
    Reduces V (j z * algebraMap A Ω (Algebra.trace A L (w/z))) r := by
  let f (σ : L →ₐ[A] Ω) := if σ = j then r else 0
  have he (σ : L →ₐ[A] Ω) : Reduces V (j z * σ (w/z)) (f σ) := by
    rw [map_div₀,← mul_div_assoc,mul_comm (j z),mul_div_assoc]
    by_cases h : σ = j
    · subst σ
      rw [div_self ((map_ne_zero_iff j j.injective).mpr hz.1),mul_one]
      simpa only [f,if_true] using hw
    obtain ⟨t,ht⟩ := hi σ
    simpa only [f,if_neg h,mul_zero] using ht.mul (hz.2 σ h)
  rw [trace_eq_sum_embeddings Ω,Finset.mul_sum]
  have hu := Reduces.sum univ he
  simpa [f] using hu

theorem trace_lift (hw : Reduces V (j w) r)
    (hi : ∀ σ : L →ₐ[A] Ω, ∃ t, Reduces V (σ w) t) :
    ∃ a : A, Reduces V (algebraMap A Ω a) r := by
  have ho : Reduces V (j 1) 1 := by rw [map_one];exact Reduces.one V
  have ho' (σ : L →ₐ[A] Ω) : ∃ t, Reduces V (σ 1) t := by
    rw [map_one];exact ⟨1,Reduces.one V⟩
  have he := (weighted_trace j hz hw hi).div (weighted_trace j hz ho ho') one_ne_zero
  rw [mul_div_mul_left _ _ ((map_ne_zero_iff j j.injective).mpr hz.1),← map_div₀,div_one] at he
  exact ⟨_,he⟩

theorem trace_lift_all [Infinite k] (hl : BaseLifts A k V) (hw : Reduces V (j w) r) :
    ∃ a : A, Reduces V (algebraMap A Ω a) r := by
  obtain ⟨d,s,hd,he⟩ := shift_bounded hl w
  have hh := hw.add hd
  rw [← j.commutes,← map_add] at hh
  have hn : r + algebraMap k (Resid V) s ≠ 0 := fun h => he j (h ▸ hh)
  have hi (σ : L →ₐ[A] Ω) : ∃ t, Reduces V (σ (w + algebraMap A L d)⁻¹) t := by
    rw [map_inv₀]
    exact inverse_integral (he σ)
  have hu := hh.inv hn
  rw [← map_inv₀] at hu
  obtain ⟨a,ha⟩ := trace_lift j hz hu hi
  have hv := (ha.inv (inv_ne_zero hn)).sub hd
  rw [inv_inv,add_sub_cancel_right,← map_inv₀,← map_sub] at hv
  exact ⟨_,hv⟩

end Septic.HasseWitt
