import Septic.NormalizeExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Trace.Basic

/-! Записка 45. Над одним нормированным местом получаем для каждого
вложения нормированное место над тем же значением параметра. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {Ω : Type} [Field Ω] {K : IntermediateField F M}

theorem extend_curve_place (v : Valuation M ℤᵐ⁰) (j : M →+* Ω) :
    ∃ V : ValuationSubring Ω, OverValuation v (V.valuation.comap j) := by
  let f := j.comp v.valuationSubring.subtype
  obtain ⟨V,hV,hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  let g := f.codRestrict V.toSubring hV
  refine ⟨V,fun a ha => (V.valuation_le_one_iff _).mpr (hV ⟨a,ha⟩),?_⟩
  intro a ha
  let b : v.valuationSubring := ⟨a,ha.le⟩
  have hn : b ∈ IsLocalRing.maximalIdeal v.valuationSubring := by
    rw [v.mem_maximalIdeal_iff]; exact ha
  have he : g b ∈ IsLocalRing.maximalIdeal V := fun hh =>
    hn (IsLocalHom.map_nonunit (f := g) _ hh)
  exact (V.valuation_lt_one_iff _).mp he

variable [CharZero M] [Algebra M Ω] [Algebra K Ω]
    {V : ValuationSubring Ω}

theorem CurveField.conjugate_place (h : CurveField F M) (hv : CurvePlace F v)
    (ho : OverValuation v (V.valuation.comap (algebraMap M Ω)))
    (hx : Transcendental F x) (hm : x ∈ K) (hl : v x < 1)
    (σ : M →ₐ[K] Ω) (hs : ∀ a : K, algebraMap K Ω a = algebraMap M Ω a.val) :
    ∃ w, CurvePlace F w ∧ OverValuation w (V.valuation.comap σ.toRingHom) ∧ w x < 1 := by
  have he {a : M} (ha : a ∈ K) : σ a = algebraMap M Ω a :=
    (σ.commutes (⟨a,ha⟩ : K)).trans (hs _)
  apply h.normalize_extension _ hx
  · change V.valuation (σ x) < 1
    rw [he hm]
    exact ho.small x hl
  · intro a
    change V.valuation (σ (algebraMap F M a)) ≤ 1
    rw [he (K.algebraMap_mem a)]
    exact ho.integral _ (hv.2 a)

end Septic
