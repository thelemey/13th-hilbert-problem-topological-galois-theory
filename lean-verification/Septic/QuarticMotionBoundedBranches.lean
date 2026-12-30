import Septic.HasseResidueClosed
import Mathlib.FieldTheory.Extension

/-! Записка 62. §9. Целость всех ветвей переносится на любое продолжение исходного нормирования. -/
namespace Septic.QuarticMotion
open Polynomial IntermediateField
open scoped Classical
variable {L M N : Type} [Field L] [Field M] [Field N] [Algebra L M] [Algebra L N]
    {V : ValuationSubring M} {W : ValuationSubring N} {x : M}

def SameBase (L : Type) [Field L] [Algebra L M] [Algebra L N]
    (V : ValuationSubring M) (W : ValuationSubring N) :=
  ∀ c : L, algebraMap L M c ∈ V ↔ algebraMap L N c ∈ W

def AllBranches (L M N : Type) [Field L] [Field M] [Field N] [Algebra L M] [Algebra L N] :=
  ∀ z : M, (minpoly L z).Splits (algebraMap L N)

theorem SameBase.bounded [Algebra.IsAlgebraic L M] (h : SameBase L V W)
    (hs : AllBranches L M N) (hx : ∀ φ : M →ₐ[L] N, φ x ∈ W) : x ∈ V := by
  let p := minpoly L x
  have hm : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hc : p.map (algebraMap L N) ∈ lifts (algebraMap W N) := by
    apply mem_lift_of_splits_of_roots_mem_range W
      ((splits_id_iff_splits _).mpr (hs x)) (hm.map _)
    intro a ha
    obtain ⟨φ,rfl⟩ := exists_algHom_of_splits_of_aeval
      (fun z : M => ⟨Algebra.IsIntegral.isIntegral z,hs z⟩)
      (x:=x) (y:=a) ((mem_roots_map_of_injective (algebraMap L N).injective hm.ne_zero).mp ha)
    exact ⟨⟨φ x,hx φ⟩,rfl⟩
  have hd : p.map (algebraMap L M) ∈ lifts V.subtype := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    have hu := (lifts_iff_coeff_lifts _).mp hc i
    rw [coeff_map] at hu ⊢
    obtain ⟨a,ha⟩ := hu
    exact ⟨⟨_,(h _).mpr (ha ▸ a.property)⟩,rfl⟩
  obtain ⟨q,hq,_,hqm⟩ := lifts_and_degree_eq_and_monic hd (hm.map _)
  have hi : IsIntegral V x := by
    refine ⟨q,hqm,(eval_map V.subtype x).symm.trans ?_⟩
    rw [hq,eval_map]
    exact minpoly.aeval L x
  letI : IsIntegrallyClosed V := by
    exact (congrArg (fun A : ValuationSubring M => IsIntegrallyClosed A)
      V.valuationSubring_valuation).mp
      (Valuation.valuationSubring.integers V.valuation).isIntegrallyClosed
  obtain ⟨a,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact a.property

end Septic.QuarticMotion
