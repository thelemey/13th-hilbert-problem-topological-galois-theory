import Septic.Reduction
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Записка 55. §6. Алгебраическая замкнутость поля вычетов любого нормирования алгебраически замкнутого поля. -/
namespace Septic.HasseWitt
open Polynomial IsLocalRing
variable {K k : Type} [Field K] [Field k]

theorem closed_of_valuation [IsAlgClosed K] (W : ValuationSubring K)
    (j : W →+* k) (hj : Function.Surjective j) : IsAlgClosed k := by
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  have hl : p ∈ lifts j := (lifts_iff_coeff_lifts p).mpr fun n => hj (p.coeff n)
  obtain ⟨q,hq,hd,hm⟩ := lifts_and_degree_eq_and_monic hl hp
  have hdeg : (q.map W.subtype).degree ≠ 0 := by
    rw [hm.degree_map W.subtype,hd]
    exact (degree_pos_of_irreducible hi).ne'
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (q.map W.subtype) hdeg
  have hx' : IsIntegral W x := ⟨q,hm,(eval_map W.subtype x).symm.trans hx⟩
  letI : IsIntegrallyClosed W := by
    exact (congrArg (fun A : ValuationSubring K => IsIntegrallyClosed A)
      W.valuationSubring_valuation).mp
      (Valuation.valuationSubring.integers W.valuation).isIntegrallyClosed
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hx'
  have he : q.eval u = 0 := by
    apply (show Function.Injective W.subtype from Subtype.val_injective)
    rw [map_zero,← eval₂_at_apply,← eval_map,show W.subtype u = x from hu]
    exact hx
  exact ⟨j u,by rw [← hq,eval_map,eval₂_at_apply,he,map_zero]⟩

theorem residue_closed [IsAlgClosed K] (W : ValuationSubring K) : IsAlgClosed (Resid W) :=
  closed_of_valuation W (residue W) residue_surjective

end Septic.HasseWitt
