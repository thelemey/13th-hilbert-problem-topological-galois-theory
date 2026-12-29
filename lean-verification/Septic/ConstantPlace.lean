import Septic.CompositeDegree
import Septic.ExhaustPoles

/-! Записка 49, §7. Продолжение нормирования без изменения порядков при расширении констант. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {k F M K : Type} [Field k] [Field F] [Field M] [Field K]
    [Algebra k M] [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]
    {j : M →ₐ[k] K} {x : M} {v : Valuation M ℤᵐ⁰} {w : Valuation K ℤᵐ⁰}
    {d : Derivation k M M} {D : Derivation F K K}
    [CharZero k] [CharZero M] [CharZero K] [IsAlgClosed k] [IsAlgClosed F]
    (h : CurveField k M) (hK : CurveField F K)
    (gen : adjoin F (Set.range j) = ⊤)
    (ht : ∀ a : M, Transcendental k a → Transcendental F (j a))
include h hK gen ht

open Module

theorem CurveField.constant_place (hv : CurvePlace k v) :
    ∃ w, CurvePlace F w ∧ ∀ a, placeOrder w (j a) = placeOrder v a := by
  obtain ⟨n,hn,x,hp⟩ := (h.gap_bound hv).some_pole
  have hx := hp.transcendental hv hn
  have hx' := ht x hx
  obtain ⟨w,hw,h₀⟩ := hK.pole_exists hx'
  have hc (a : k) : w (j (algebraMap k M a)) ≤ 1 := by
    rw [j.commutes,IsScalarTower.algebraMap_apply k F K]
    exact hw.2 _
  have hs : w (j x⁻¹) < 1 := by
    rw [map_inv₀,w.map_inv]
    exact inv_lt_one_of_one_lt₀ ((order_neg _ ((map_ne_zero_iff _ j.injective).mpr hp.1)).mp h₀)
  obtain ⟨u,hu,ho,_⟩ := h.normalize_extension (w := w.comap j.toRingHom)
    hc (inverse_transcendental hx) hs
  have he : u = v := by
    by_contra he
    have hh : w (j x) ≤ 1 := ho.integral _ (hp.2.2 u hu he)
    exact h₀.not_ge (order_nonneg _ hh)
  subst u
  let e := placeOrder w (j (localParameter v))
  have hpos : 0 < e := (order_pos _ ((map_ne_zero_iff _ j.injective).mpr hv.parameter.1)).mpr
    (ho.small _ hv.parameter.small)
  have he' (a) (ha : a ≠ 0) : placeOrder w (j a) = e * placeOrder v a :=
    order_scale (w := w.comap j.toRingHom) ho.integral hv.parameter.1 hv.parameter.2 ha
  have hl := he' x hp.1
  rw [hp.2.1] at hl
  have hm : placeOrder w (j x) ≤ -(n:ℤ) := by
    rw [hl,mul_neg,neg_le_neg_iff]
    exact le_mul_of_one_le_left (Int.natCast_nonneg n) hpos
  letI := finite_parameter h.fg h.trdeg hx
  have hf := (parameter_change_le (x := x) gen).trans_eq (hp.degree hv hn h)
  have hh := (hK.exhaust_poles hx' hw hn hf hm).2.1
  have hone : e = 1 := mul_right_cancel₀ (show -(n:ℤ) ≠ 0 by omega)
    (hl.symm.trans (hh.trans (one_mul _).symm))
  refine ⟨w,hw,fun a => ?_⟩
  by_cases ha : a = 0
  · simp [ha,placeOrder]
  rw [he' a ha,hone,one_mul]

theorem CurveField.constants_gap_le :
    gapGenus F K ≤ gapGenus k M := by
  obtain ⟨v,hv⟩ := h.has_place
  obtain ⟨w,hw,he⟩ := h.constant_place hK gen ht hv
  rw [h.genus_eq hv,hK.genus_eq hw]
  apply Set.ncard_le_ncard _ (h.finite_gaps hv)
  intro n hn
  have hg : IsGap F w n := hn
  refine ⟨hg.1,?_⟩
  rintro ⟨a,ha⟩
  have hx := ha.transcendental hv hg.1
  letI := finite_parameter h.fg h.trdeg hx
  have hf := (parameter_change_le (x := a) gen).trans_eq (ha.degree hv hg.1 h)
  exact hg.2 ⟨_,hK.exhaust_poles (ht a hx) hw hg.1 hf ((he a).trans ha.2.1).le⟩

end Septic
