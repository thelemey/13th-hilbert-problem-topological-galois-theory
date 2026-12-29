import Septic.SmallConstants

/-! Записка 52. Конечная опора алгебраических зависимостей в произвольном множестве образующих. -/
namespace Septic.Ninety
open IntermediateField Polynomial
open scoped Classical IntermediateField
variable {F P : Type} [Field F] [Field P] [Algebra F P] {s : Set P} {x : P}

theorem algebraic_support (hx : IsAlgebraic (adjoin F s) x) :
    ∃ t : Finset P, (t : Set P) ⊆ s ∧ IsAlgebraic (adjoin F (t : Set P)) x := by
  let D := adjoin F s
  obtain ⟨p,hp,hz⟩ := hx
  choose t ht hc using fun n => exists_finset_of_mem_adjoin (p.coeff n).property
  let u := p.support.biUnion t
  let B := adjoin F (u : Set P)
  have he (n : ℕ) : (p.coeff n).val ∈ B := by
    by_cases hn : n ∈ p.support
    · exact adjoin.mono F _ _ (show (t n : Set P) ⊆ (u : Set P) from
        fun _ h => Finset.mem_biUnion.mpr ⟨n,hn,h⟩) (hc n)
    rw [notMem_support_iff.mp hn]
    exact B.zero_mem
  refine ⟨u,?_,?_⟩
  · intro y hy
    obtain ⟨n,_,h⟩ := Finset.mem_biUnion.mp hy
    exact ht n h
  have hl : p.map (algebraMap D P) ∈ lifts (algebraMap B P) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro n
    rw [coeff_map]
    exact ⟨⟨_,he n⟩,rfl⟩
  obtain ⟨q,hq⟩ := (lifts_iff_set_range _).mp hl
  refine ⟨q,fun h => Polynomial.map_ne_zero (f:=algebraMap D P) hp ?_,?_⟩
  · rw [← hq,h,Polynomial.map_zero]
  · change aeval x q = 0
    rw [aeval_def,eval₂_eq_eval_map,hq,eval_map_algebraMap]
    exact hz

theorem finite_support {w : Set P} (hw : w.Finite)
    (h : ∀ a ∈ w, IsAlgebraic (adjoin F s) a) :
    ∃ t : Set P, t.Finite ∧ t ⊆ s ∧ ∀ a ∈ w, IsAlgebraic (adjoin F t) a := by
  choose t ht ha using fun a : w => algebraic_support (h a a.property)
  letI := hw.fintype
  let u := ⋃ a : w, (t a : Set P)
  refine ⟨u,Set.finite_iUnion (fun a => (t a).finite_toSet),Set.iUnion_subset ht,?_⟩
  intro a hwa
  apply algebraic_adjoin_of (s:=(t ⟨a,hwa⟩ : Set P)) (F:=adjoin F u)
    (fun z => algebraic_mem_of ((adjoin F u).algebraMap_mem z)) _ (ha ⟨a,hwa⟩)
  exact fun z hz => algebraic_mem_of (subset_adjoin F _ (Set.mem_iUnion.mpr ⟨⟨a,hwa⟩,hz⟩))

end Septic.Ninety
