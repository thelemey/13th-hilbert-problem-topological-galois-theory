import Septic.FrobeniusShortOrder
import Septic.LineTransport

/-! Записка 54. §4. В точке с ненулевой ординатой инволюция меняет место. В слое степени два обе кратности равны единице. -/
namespace Septic.Frobenius
open Finset Polynomial IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [IsAlgClosed F] [Field M] [CharP M 17] [Algebra F M]
    {x : M} {v : Valuation M ℤᵐ⁰}
open Module
variable {d : Derivation F M M} {t w : M} {a : F}
    (h : CurveField F M) (ht : Transcendental F t) (hd : finrank F⟮t⟯ M ≤ 2)

variable (σ : M ≃ₐ[F] M) (hσ : σ t = t) (hs : σ w = -w)

include h hs

theorem distinct_place (hv : CurvePlace F v) (hw : v w = 1) :
    v ≠ v.comap σ.toRingEquiv.toRingHom := by
  obtain ⟨b,hb⟩ := h.residue hv hw.le
  intro he
  have hh : v (-w - algebraMap F M b) < 1 := by
    have hh := he ▸ hb
    change v (σ (w - algebraMap F M b)) < 1 at hh
    rwa [map_sub,hs,σ.commutes] at hh
  have h₂ : v (2:M) = 1 := by
    apply val_one_of_order (two_ne M)
    simpa only [map_ofNat] using hv.constant_order (2:F)
  have hc := v.map_sub_lt hb hh
  rw [sub_sub_sub_cancel_right,sub_neg_eq_add,← two_mul,map_mul,h₂,hw,mul_one] at hc
  exact lt_irrefl _ hc

include ht hd hσ

theorem multiplicity_at_unit (hv : CurvePlace F v) (hw : v w = 1)
    (hz : v (t - algebraMap F M a) < 1) : placeOrder v (t - algebraMap F M a) = 1 := by
  let u := v.comap σ.toRingEquiv.toRingHom
  have hu : CurvePlace F u := Parameters.line_pull (τ:=RingEquiv.refl F)
    (σ:=σ.toRingEquiv) σ.commutes hv
  have hz' : u (t - algebraMap F M a) < 1 := by
    change v (σ (t - algebraMap F M a)) < 1
    rwa [map_sub,hσ,σ.commutes]
  have he := two_indices h (shift_trans ht a) hv hz hu hz' (distinct_place h σ hs hv hw)
  rw [shifted_degree] at he
  have h₁ := (short_order h ht hv hz).1
  have h₂ := (short_order h ht hu hz').1
  omega

end Septic.Frobenius
