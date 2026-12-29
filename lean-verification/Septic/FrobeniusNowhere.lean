import Septic.FrobeniusDistinctPlace
import Septic.FrobeniusRegular
import Septic.FormCount

/-! Записка 54. §4. Дифференциал dt/w не имеет нулей в двойном поле с инволюцией w ↦ −w. -/
namespace Septic.Frobenius
open Finset Polynomial IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [IsAlgClosed F] [Field M] [CharP M 17] [Algebra F M]
    {x : M} {v : Valuation M ℤᵐ⁰}
open Module
variable {d : Derivation F M M} {t w : M} {a : F}
    (h : CurveField F M) (ht : Transcendental F t) (hd : finrank F⟮t⟯ M ≤ 2)

variable (σ : M ≃ₐ[F] M) (hσ : σ t = t) (hs : σ w = -w) (hw : w ≠ 0)
    (hn : d ≠ 0)
include h ht hd σ hσ hs hw hn

theorem chart_unit (hv : CurvePlace F v) (hv' : v t ≤ 1) (hu : v w ≤ 1)
    (hr : v (d t / w) ≤ v (d (localParameter v))) :
    v (d t / w) = v (d (localParameter v)) := by
  obtain ⟨a,ha⟩ := h.residue hv hv'
  have he := short_difference h ht hd hv ha hn
  have hh := short_order h ht hv ha
  have hdt := derivative_ne h hn (short_separating h ht hd)
  have hl := order_ge_of_bound (div_ne_zero hdt hw) hr
  rw [order_div v hdt hw] at hl
  have hp := derivative_ne h hn (uniformizer_outside F hv.parameter)
  apply order_equal_val (div_ne_zero hdt hw) hp
  rw [order_div v hdt hw]
  rcases hu.eq_or_lt with hu'|hu'
  · have hm := multiplicity_at_unit h ht hd σ hσ hs hv hu' ha
    rw [order_of_unit _ hu']
    omega
  · have hm := (order_pos v hw).mpr hu'
    omega

theorem elliptic_unit (hc : w^2 = cubic t) (hv : CurvePlace F v) :
    v (d t / w) = v (d (localParameter v)) := by
  rcases le_or_gt (v t) 1 with hm|hm
  · have hu : v (w^2) ≤ 1 := by
      let z : v.valuationSubring := ⟨t,hm⟩
      rw [hc,cubic]
      exact (7*z^3-5*z+2).property
    rw [map_pow] at hu
    exact chart_unit h ht hd σ hσ hs hw hn hv hm
      (le_of_not_gt fun h => (one_lt_pow₀ h (by decide : (2:ℕ) ≠ 0)).not_ge hu)
      (regular h d hw hc v hv)
  have ht' : t ≠ 0 := fun he => by simp [he] at hm
  have hd' : finrank F⟮t⁻¹⟯ M ≤ 2 := by rw [inverse_parameter];exact hd
  have hv' : v t⁻¹ ≤ 1 := by rw [v.map_inv];exact inv_le_one_of_one_le₀ hm.le
  have hu : v ((w/t^2)^2) ≤ 1 := by
    let z : v.valuationSubring := ⟨t⁻¹,hv'⟩
    rw [rev_pair hc ht',revCubic]
    exact (7*z-5*z^3+2*z^4).property
  rw [map_pow] at hu
  have hw' := div_ne_zero hw (pow_ne_zero 2 ht')
  have he := chart_unit h (inverse_transcendental ht) hd' σ (by rw [map_inv₀,hσ])
    (w:=w/t^2) (by rw [map_div₀,map_pow,hσ,hs,neg_div]) hw' hn hv hv'
    (le_of_not_gt fun h => (one_lt_pow₀ h (by decide : (2:ℕ) ≠ 0)).not_ge hu)
    (at_origin h hv d hv' hw' (rev_pair hc ht'))
  rwa [rev_form d ht' hw,v.map_neg] at he

end Septic.Frobenius
