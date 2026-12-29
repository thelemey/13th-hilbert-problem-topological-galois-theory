import Septic.CoverPlace

/-! Записка 49, §7. Конечный набор мест, учитывающий оба канонических дивизора и все точки ветвления. -/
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

theorem CurveField.hurwitz_support (hd : d ≠ 0) (hD : D ≠ 0)
    (he : ∀ t, D (algebraMap M K t) = algebraMap M K (d t)) :
    ∃ (S : Finset (Valuation M ℤᵐ⁰)) (T : Valuation M ℤᵐ⁰ → Finset (Valuation K ℤᵐ⁰)),
      CanonicalSupport d S ∧ CanonicalSupport D (S.biUnion T) ∧
      (∀ v, CurvePlace F v → ∀ w, w ∈ T v ↔ CurvePlace F w ∧ AbovePlace v w) ∧
      (∀ v, CurvePlace F v → ∑ w ∈ T v, ramIndex v w = (finrank M K:ℤ)) ∧
      (∀ v, CurvePlace F v → ∀ w : Valuation K ℤᵐ⁰, CurvePlace F w → AbovePlace v w → ramIndex v w ≠ 1 → v ∈ S) := by
  obtain ⟨A,hA⟩ := h.canonical_support hd
  obtain ⟨B,hB⟩ := hK.canonical_support hD
  let j := IsScalarTower.toAlgHom F M K
  have hh (w : Valuation K ℤᵐ⁰) (hw : CurvePlace F w) : ∃ v, CurvePlace F v ∧ AbovePlace v w :=
    h.restrict_place hK j hw
  choose! p hp hp' using hh
  choose! T hT ht using fun v hv => h.fiber_indices hK (v := v) hv
  let S := A ∪ B.image p
  have hs : CanonicalSupport d S := by
    refine hA.enlarge ?_ subset_union_left
    intro v hv
    rcases mem_union.mp hv with ha|hb
    · exact hA.valid v ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    exact hp w (hB.valid w hw)
  have hc : CanonicalSupport D (S.biUnion T) := by
    apply hB.enlarge
    · intro w hw
      obtain ⟨v,hv,hh'⟩ := mem_biUnion.mp hw
      exact ((hT v (hs.valid v hv) w).mp hh').1
    intro w hw
    have hu := hB.valid w hw
    exact mem_biUnion.mpr ⟨p w,mem_union_right _ (mem_image_of_mem p hw),
      (hT _ (hp w hu) _).mpr ⟨hu,hp' w hu⟩⟩
  refine ⟨S,T,hs,hc,hT,ht,?_⟩
  intro v hv w hw ha hn
  by_contra hn'
  have hz := not_ne_iff.mp (mt (hs.cover v hv) hn')
  have ho : canonicalCoeff D w ≠ 0 := by
    rw [ha.canonical h hK hv hw hd hD he,hz,mul_zero,zero_add]
    exact sub_ne_zero.mpr hn
  obtain ⟨u,hu,hu'⟩ := mem_biUnion.mp (hc.cover w hw ho)
  have hu'' := hs.valid u hu
  exact hn' ((ha.unique hv hu'' ((hT u hu'' w).mp hu').2).symm ▸ hu)

end Septic
