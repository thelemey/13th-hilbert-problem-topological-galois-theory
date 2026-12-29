import Septic.HurwitzSupport
import Septic.GenusCanonical
import Septic.CurveLower

/-! Записка 49, §7. Формула Римана–Гурвица над произвольной кривой. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}
    {K : Type} [Field K] [Algebra F K] [Algebra M K] [IsScalarTower F M K]
    {w : Valuation K ℤᵐ⁰} {D : Derivation F K K}

open Module

variable [CharZero M] [CharZero K] [IsAlgClosed F] (h : CurveField F M)
    (hK : CurveField F K)
include h hK

theorem CurveField.hurwitz_formula (hd : d ≠ 0) (hD : D ≠ 0)
    (he : ∀ t, D (algebraMap M K t) = algebraMap M K (d t)) :
    ∃ (S : Finset (Valuation M ℤᵐ⁰)) (T : Valuation M ℤᵐ⁰ → Finset (Valuation K ℤᵐ⁰)),
      (∀ v ∈ S, CurvePlace F v) ∧
      (∀ v, CurvePlace F v → ∀ w, w ∈ T v ↔ CurvePlace F w ∧ AbovePlace v w) ∧
      (∀ v, CurvePlace F v → ∀ w : Valuation K ℤᵐ⁰, CurvePlace F w → AbovePlace v w → ramIndex v w ≠ 1 → v ∈ S) ∧
      2 * (gapGenus F K:ℤ) - 2 = (finrank M K:ℤ) * (2 * (gapGenus F M:ℤ) - 2)
        + ∑ v ∈ S, ∑ w ∈ T v, (ramIndex v w - 1) := by
  obtain ⟨S,T,hs,hc,hT,ht,hr⟩ := h.hurwitz_support hK hd hD he
  refine ⟨S,T,hs.valid,hT,hr,?_⟩
  have hj : Set.PairwiseDisjoint (S : Set (Valuation M ℤᵐ⁰)) T := by
    intro i hi j hj hij
    have hu := hs.valid i hi
    have hv := hs.valid j hj
    exact disjoint_left.mpr fun w h₁ h₂ =>
      hij (((hT i hu w).mp h₁).2.unique hu hv ((hT j hv w).mp h₂).2)
  rw [← hK.canonical_eq hD,← h.canonical_eq hd,hc.degree,hs.degree,
    sum_biUnion hj,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  have hv' := hs.valid v hv
  rw [← ht v hv',sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro w hw
  obtain ⟨hw',ha⟩ := (hT v hv' w).mp hw
  exact ha.canonical h hK hv' hw' hd hD he

theorem CurveField.hurwitz_bound [CharZero F] :
    (finrank M K:ℤ) * (2 * (gapGenus F M:ℤ) - 2) ≤ 2 * (gapGenus F K:ℤ) - 2 := by
  obtain ⟨d,hd⟩ := h.derivation
  obtain ⟨D,he⟩ := ConstantCurve.extend_curve_derivation h hK (IsScalarTower.toAlgHom F M K) d
  have hD : D ≠ 0 := by
    obtain ⟨t,_,ht⟩ := moving_transcendental hd
    intro hz
    have hh := he t
    rw [hz,Derivation.zero_apply] at hh
    exact ht ((map_eq_zero_iff _ (IsScalarTower.toAlgHom F M K).injective).mp hh.symm)
  obtain ⟨S,T,hs,hT,_,hh⟩ := h.hurwitz_formula hK hd hD he
  rw [hh]
  apply le_add_of_nonneg_right
  refine sum_nonneg fun v hv => sum_nonneg fun w hw => ?_
  have hu := hs v hv
  exact sub_nonneg.mpr (((hT v hu w).mp hw).2.pos hu)

end Septic
