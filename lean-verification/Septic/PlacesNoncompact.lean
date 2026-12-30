import Septic.PlacesHyperplane
import Septic.PlacesAvoidPoles

/-! Записка 59. §5. Тривиальное нормирование в замыкании нетривиальных и некомпактность. -/
namespace Septic.Places
open HasseWitt IsLocalRing Cardinal
open scoped Classical
variable {k K : Type} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}

def nontrivialOver (k K : Type) [Field k] [Field K] [Algebra k K] : Set (ValuationSubring K) :=
  {V | Over k V ∧ V ≠ ⊤}

theorem noncompact {t : K} (ht : Transcendental k t) :
    ¬ IsCompact (nontrivialOver k K) := by
  intro hc
  let U (x : K) := {V : ValuationSubring K | x ∉ V}
  have hu : nontrivialOver k K ⊆ ⋃ x, U x := by
    intro V hv
    apply Set.mem_iUnion.mpr
    by_contra hn
    apply hv.2
    exact eq_top_iff.mpr fun x _ => Classical.byContradiction fun hx => hn ⟨x,hx⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun x => (mem_clopen x).compl.isOpen) hu
  obtain ⟨V,hv,hn,he⟩ := avoid_poles ht s.finite_toSet
  obtain ⟨x,hx,hh⟩ := Set.mem_iUnion₂.mp (hs (show V ∈ nontrivialOver k K from ⟨hv,hn⟩))
  exact hh (he hx)

theorem top_in_closure {t : K} (ht : Transcendental k t) :
    (⊤ : ValuationSubring K) ∈ closure (nontrivialOver k K) := by
  by_contra hn
  have hc : closure (nontrivialOver k K) ⊆ {V | Over k V} :=
    closure_minimal (fun _ h => h.1) (over_closed k K)
  apply noncompact ht
  apply IsClosed.isCompact
  apply isClosed_of_closure_subset
  exact fun V hv => ⟨hc hv,fun e => hn (e ▸ hv)⟩

theorem closure_eq {t : K} (ht : Transcendental k t) :
    closure (nontrivialOver k K) = {V | Over k V} := by
  apply Set.Subset.antisymm (closure_minimal (fun _ h => h.1) (over_closed k K))
  intro V hv
  by_cases h : V = ⊤
  · rw [h];exact top_in_closure ht
  exact subset_closure (show V ∈ nontrivialOver k K from ⟨hv,h⟩)

end Septic.Places
