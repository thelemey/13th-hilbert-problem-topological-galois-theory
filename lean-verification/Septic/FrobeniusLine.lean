import Septic.FrobeniusShortOrder
import Septic.FrobeniusKernel

/-! Записка 54. §4. На рациональной прямой в характеристике 17 нет ненулевых регулярных дифференциалов. -/
namespace Septic.Frobenius
open Finset Polynomial IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [IsAlgClosed F] [Field M] [CharP M 17] [Algebra F M]
    {x : M} {v : Valuation M ℤᵐ⁰}
open Module
variable {d : Derivation F M M} {t w : M} {a : F}
    (h : CurveField F M) (ht : Transcendental F t) (hd : finrank F⟮t⟯ M ≤ 2)

omit [CharP M 17] [IsAlgClosed F] in
theorem nonzero_at_one (hn : d t = 1) : d ≠ 0 :=
  fun he => one_ne_zero (hn.symm.trans (by rw [he];rfl))

variable (he : finrank F⟮t⟯ M = 1)
include h ht he

theorem single_uniformizer (hv : CurvePlace F v) (hz : v t < 1) : UniformizerAt v t := by
  have hn : t ≠ 0 := by rintro rfl;exact ht isAlgebraic_zero
  have hh := (order_pos v hn).mpr hz
  have hu := index_le h ht hv hz
  exact ⟨hn,by omega⟩

theorem rational_finite (hv : CurvePlace F v) (hz : v t ≤ 1) (hn : d t = 1) :
    v (d (localParameter v)) ≤ 1 := by
  obtain ⟨a,ha⟩ := h.residue hv hz
  have hh := single_uniformizer h (shift_trans ht a) ((shifted_degree F t a).trans he) hv ha
  have hu := local_bound h hv hh d hv.parameter.small.le
  rwa [map_sub,d.map_algebraMap,sub_zero,hn,map_one] at hu

theorem rational_infinite (hv : CurvePlace F v) (hz : 1 < v t) (hn : d t = 1) :
    v (d (localParameter v)) < 1 := by
  have ht' : t ≠ 0 := fun hh => by simp [hh] at hz
  have hm : v t⁻¹ < 1 := by
    rw [← order_pos v (inv_ne_zero ht'),inv_order,neg_pos,order_neg v ht']
    exact hz
  have hh := single_uniformizer h (inverse_transcendental ht) (by rw [inverse_parameter,he]) hv hm
  have hu := local_bound h hv hh d hv.parameter.small.le
  apply hu.trans_lt
  rw [d.leibniz_inv,smul_eq_mul,hn,mul_one,v.map_neg,map_pow]
  exact pow_lt_one₀ zero_le' hm (by decide)

theorem line_space : holomorphicSpace F M = ⊥ := by
  obtain ⟨δ,hδ⟩ := normalized_derivation h (short_separating h ht (by omega))
  apply eq_bot_iff.mpr
  intro ω hω
  have hr : RegularForm δ (δ.liftKaehlerDifferential ω) := (show Holomorphic ω from hω) δ
  obtain ⟨c,hc⟩ := no_poles h (x:=δ.liftKaehlerDifferential ω) (by
    intro v hv
    apply (hr v hv).trans
    rcases le_or_gt (v t) 1 with hm|hm
    · exact rational_finite h ht he hv hm hδ
    exact (rational_infinite h ht he hv hm hδ).le)
  obtain ⟨v,hv,hp⟩ := pole_exists h ht
  have hh := (hr v hv).trans_lt (rational_infinite h ht he hv hp hδ)
  rw [← hc] at hh
  have hz : algebraMap F M c = 0 := by
    by_contra hn
    exact (hv.constant_order c).not_gt ((order_pos _ hn).mpr hh)
  change ω = 0
  rw [normalized_evaluation h hδ ω,← hc,hz,zero_smul]

theorem line_genus : finrank F (holomorphicSpace F M) = 0 := by
  rw [line_space h ht he,finrank_bot]

end Septic.Frobenius
