import Septic.FormDimension

/-! Записка 49, §7. Поднятие регулярного дифференциала
вдоль вложения полей функций кривых. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}

variable {K : Type} [Field K] [Algebra F K] [CharZero K] [CharZero M] [IsAlgClosed F]
    (h : CurveField F M) (hK : CurveField F K)
include h hK

omit [CharZero K] in
theorem CurveField.restrict_place (j : M →ₐ[F] K)
    {w : Valuation K ℤᵐ⁰} (hw : CurvePlace F w) :
    ∃ v, CurvePlace F v ∧ OverValuation v (w.comap j.toRingHom) := by
  obtain ⟨d,hd⟩ := h.derivation
  obtain ⟨t,ht,_⟩ := moving_transcendental hd
  obtain ⟨x,hx,hx'⟩ : ∃ x, Transcendental F x ∧ w (j x) < 1 := by
    rcases le_or_gt (w (j t)) 1 with hp|hp
    · obtain ⟨b,hb⟩ := hK.residue hw hp
      refine ⟨_,shift_transcendental ht b,?_⟩
      rw [map_sub,j.commutes,w.map_sub_swap]
      exact hb
    · refine ⟨_,inverse_transcendental ht,?_⟩
      rw [map_inv₀,w.map_inv]
      exact inv_lt_one_of_one_lt₀ hp
  have hc (b : F) : w (j (algebraMap F M b)) ≤ 1 := by rw [j.commutes]; exact hw.2 b
  obtain ⟨v,hv,ho,_⟩ := h.normalize_extension (w := w.comap j.toRingHom) hc hx hx'
  exact ⟨v,hv,ho⟩

theorem RegularForm.pullback (j : M →ₐ[F] K) {D : Derivation F K K}
    (hd : d ≠ 0) (he : ∀ a, D (j a) = j (d a)) (ha : RegularForm d a) :
    RegularForm D (j a) := by
  intro w hw
  obtain ⟨v,hv,ho⟩ := h.restrict_place hK j hw
  let t := localParameter v
  have hn := h.uniformizer_ne hv hv.parameter hd
  have hb : v (a/d t) ≤ 1 := by
    rw [v.map_div]
    exact div_le_one_of_le₀ (ha v hv) zero_le'
  have hu : w (j (a/d t)) ≤ 1 := ho.integral _ hb
  have hm : w (j t) ≤ 1 := ho.integral _ hv.parameter.small.le
  have he' : j a = j (a/d t) * D (j t) := by rw [he,← map_mul,div_mul_cancel₀ _ hn]
  rw [he']
  exact val_mul_bound hu (hK.uniformizer_bound hw hw.parameter D hm)

end Septic
