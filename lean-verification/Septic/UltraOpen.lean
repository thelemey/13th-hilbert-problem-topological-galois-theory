import Septic.GenericUltra

/-! Записка 47. Если свойство выполнено почти всюду для каждого
ультрафильтра с независимой точкой, то оно выполнено на одном
главном открытом множестве. -/
namespace Septic
open Filter
variable {ι M : Type} [Field M] {U : Ultrafilter ι}
open scoped Ultra
open MvPolynomial Finset
variable {σ : Type}

theorem ultra_open (x : ι → σ → M) (P : ι → Prop)
    (h : ∀ L : Ultrafilter ι, AlgebraicIndependent M (ultraTuple L x) →
      ∀ᶠ i in (L : Filter ι), P i) :
    ∃ p : MvPolynomial σ M, p ≠ 0 ∧ ∀ i, eval (x i) p ≠ 0 → P i := by
  classical
  by_contra! hh
  let Q := {p : MvPolynomial σ M // p ≠ 0}
  let s (p : Q) := {i | eval (x i) p.val ≠ 0 ∧ ¬ P i}
  have ht (T : Finset (Set ι)) (ht : (T : Set (Set ι)) ⊆ Set.range s) :
      (⋂₀ (T : Set (Set ι))).Nonempty := by
    have hs (t : T) : ∃ p, s p = t.val := ht t.property
    choose p hp using hs
    have hn : ∏ t : T, (p t).val ≠ 0 := prod_ne_zero_iff.mpr fun t _ => (p t).property
    obtain ⟨i,hi,hi'⟩ := hh _ hn
    rw [map_prod] at hi
    refine ⟨i,Set.mem_sInter.mpr ?_⟩
    intro t hT
    rw [← show s (p ⟨t,hT⟩) = t from hp _]
    exact ⟨prod_ne_zero_iff.mp hi _ (mem_univ _),hi'⟩
  obtain ⟨L,hl⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty _ ht
  have hs (p : Q) : ∀ᶠ i in (L : Filter ι), eval (x i) p.val ≠ 0 ∧ ¬ P i :=
    hl (Set.mem_range_self p)
  have he : AlgebraicIndependent M (ultraTuple L x) := by
    apply algebraicIndependent_iff.mpr
    intro p hp
    by_contra hn
    rw [ultra_eval] at hp
    exact (germ_nonzero (U := L) (f := fun i => eval (x i) p)).mpr
      ((hs ⟨p,hn⟩).mono fun _ ha => ha.1) hp
  obtain ⟨_,h₁,_,h₂⟩ := ((h L he).and (hs ⟨1,one_ne_zero⟩)).exists
  exact h₂ h₁

end Septic
