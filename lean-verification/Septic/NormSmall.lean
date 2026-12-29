import Septic.CoverPlace
import Mathlib.RingTheory.Norm.Transitivity

/-! Записка 49, §7. Распознавание нуля нормы в слое. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}
    {K : Type} [Field K] [Algebra F K] [Algebra M K] [IsScalarTower F M K]
    {w : Valuation K ℤᵐ⁰} {D : Derivation F K K}
    {T : Finset (Valuation K ℤᵐ⁰)} {y : K} [CharZero M] [CharZero K]
    [IsAlgClosed F] [FiniteDimensional M K]

open Algebra

theorem product_integral {Γ ι : Type} [LinearOrderedCommGroupWithZero Γ]
    (s : Finset ι) (f : ι → Γ) (h : ∀ i, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact mul_le_one₀ (h i) zero_le' ih

variable (hK : CurveField F K) (hv : CurvePlace F v)
include hK hv

omit [FiniteDimensional M K] [CharZero M] in
theorem CurveField.norm_place {V : ValuationSubring (AlgebraicClosure K)}
    (hV : OverValuation v (V.valuation.comap (algebraMap M (AlgebraicClosure K))))
    (σ : K →ₐ[M] AlgebraicClosure K) :
    ∃ w, CurvePlace F w ∧ AbovePlace v w ∧ OverValuation w (V.valuation.comap σ.toRingHom) := by
  let t := localParameter v
  have hc (a : F) : V.valuation (σ (algebraMap F K a)) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply F M K,σ.commutes]
    exact hV.integral _ (hv.2 a)
  have ht : Transcendental F (algebraMap M K t) := by
    intro he
    let j := IsScalarTower.toAlgHom F M K
    exact hv.transcendental (x := t) (by rw [show placeOrder v t = 1 from hv.parameter.2];decide)
      ((isAlgebraic_algHom_iff j j.injective).mp he)
  have hm : V.valuation (σ (algebraMap M K t)) < 1 := by
    rw [σ.commutes]
    exact hV.small _ hv.parameter.small
  obtain ⟨w,hw,ho,_⟩ := hK.normalize_extension (w := V.valuation.comap σ.toRingHom) hc ht hm
  refine ⟨w,hw,⟨?_,?_⟩,ho⟩
  · intro a ha
    apply ho.reflect
    change V.valuation (σ (algebraMap M K a)) ≤ 1
    rw [σ.commutes]
    exact hV.integral _ ha
  intro a ha
  apply ho.reflect_lt
  change V.valuation (σ (algebraMap M K a)) < 1
  rw [σ.commutes]
  exact hV.small _ ha

theorem CurveField.norm_small (ha : AbovePlace v w)
    (hy : ∀ u, CurvePlace F u → AbovePlace v u → u y ≤ 1) (hs : w y < 1) :
    v (norm M y) < 1 := by
  obtain ⟨V,hV⟩ := extend_curve_place w (algebraMap K (AlgebraicClosure K))
  have ho : OverValuation v (V.valuation.comap (algebraMap M (AlgebraicClosure K))) := by
    rw [IsScalarTower.algebraMap_eq M K (AlgebraicClosure K)]
    exact ⟨fun a he => hV.integral _ (ha.1 a he),fun a he => hV.small _ (ha.2 a he)⟩
  apply ho.reflect_lt
  change V.valuation (algebraMap M (AlgebraicClosure K) (norm M y)) < 1
  rw [norm_eq_prod_embeddings,map_prod]
  let ι := IsScalarTower.toAlgHom M K (AlgebraicClosure K)
  rw [← prod_erase_mul _ _ (mem_univ ι)]
  refine mul_lt_one_of_nonneg_of_lt_one_right (product_integral _ _ ?_) zero_le' (hV.small y hs)
  intro σ
  obtain ⟨u,hu,hu',hv'⟩ := hK.norm_place hv ho σ
  exact hv'.integral _ (hy _ hu hu')

theorem CurveField.norm_unit
    (hy : ∀ u, CurvePlace F u → AbovePlace v u → u y = 1) : v (norm M y) = 1 := by
  obtain ⟨V,hV⟩ := extend_curve_place v (algebraMap M (AlgebraicClosure K))
  have he : V.valuation (algebraMap M (AlgebraicClosure K) (norm M y)) = 1 := by
    rw [norm_eq_prod_embeddings,map_prod]
    apply Finset.prod_eq_one
    intro σ _
    obtain ⟨u,hu,hu',hv'⟩ := hK.norm_place hv hV σ
    exact hv'.unit (hy _ hu hu')
  exact (hV.reflect he.le).eq_or_lt.resolve_right fun hl => (hV.small _ hl).ne he

end Septic
