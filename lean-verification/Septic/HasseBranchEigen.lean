import Septic.HasseBranchSeries

/-! Записка 55. §4. Инвариантные ряды и ряды, меняющие знак при z ↦ −z. -/
namespace Septic.HasseWitt
open Finset Frobenius PowerSeries
open scoped Classical PowerSeries
variable {k : Type} [Field k]

namespace Branch

variable [CharP k 17] {f : k⟦X⟧}

theorem opposed {a : k} (h : -a = a) : a = 0 := by
  have he : (2:k)*a = 0 := by rw [two_mul];exact neg_eq_iff_add_eq_zero.mp h
  exact (mul_eq_zero.mp he).resolve_left (two_unit k)

theorem even_series (h : rescale (-1:k) f = f) : ∃! g, f = ram k g := by
  refine ⟨mk (fun d => coeff (2*d) f),?_,?_⟩
  · ext n
    obtain ⟨d,rfl|rfl⟩ : ∃ d, n = 2*d ∨ n = 2*d+1 := ⟨n/2,by omega⟩
    · rw [even_coeff,coeff_mk]
    rw [odd_coeff]
    apply opposed
    have hh := congrArg (coeff (2*d+1)) h
    rwa [coeff_rescale,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,neg_one_mul] at hh
  intro g hg
  ext d
  rw [coeff_mk,hg,even_coeff]

theorem odd_series (h : rescale (-1:k) f = -f) : ∃! g, f = X * ram k g := by
  have hc : constantCoeff f = 0 := by
    have hh := congrArg (coeff 0) h
    rw [coeff_rescale,pow_zero,one_mul,map_neg,coeff_zero_eq_constantCoeff_apply] at hh
    exact opposed hh.symm
  obtain ⟨u,rfl⟩ := X_dvd_iff.mpr hc
  rw [map_mul,rescale_neg_one_X,neg_mul,neg_inj] at h
  obtain ⟨v,hv,_⟩ := even_series (mul_left_cancel₀ X_ne_zero h)
  exact ⟨v,by rw [hv],fun w hw => injective k ((mul_left_cancel₀ X_ne_zero hw).symm.trans hv)⟩


end Branch

end Septic.HasseWitt
