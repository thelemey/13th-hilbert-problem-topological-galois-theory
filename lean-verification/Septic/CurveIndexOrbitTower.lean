import Septic.CurveIndexOrbitPolynomial

/-! Записка 04. §4. Инъективность на всей алгебре упорядоченных корней. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {k R K ι : Type} [Field k] [CommRing R] [Algebra k R] [CommRing K] [IsDomain K]
    {φ : R →+* K} {A : Subalgebra k R} {x : R} {y : ι → K}
variable {t : ι → R} {I : Finset ι} {i : ι}

def Moves (φ : R →+* K) (A : Subalgebra k R) (t : ι → R) (I : Finset ι) :=
  ∀ i ∈ I, ∀ j ∈ I, ∃ g : K →+* K, FixesImage φ A g ∧ g (φ (t i)) = φ (t j) ∧
    ∀ l, l ≠ i → l ≠ j → g (φ (t l)) = φ (t l)

theorem Separates.tower [Nontrivial R] (h : Separates φ A)
    (hi : Function.Injective (φ ∘ t)) (hp : Descends A t I) (hg : Moves φ A t I) :
    ∃ B : Subalgebra k R, A ≤ B ∧ (∀ i ∈ I, t i ∈ B) ∧ Separates φ B := by
  induction I using Finset.induction_on generalizing A with
  | empty => exact ⟨A,le_rfl,by simp,h⟩
  | @insert i I hn ih =>
    let B := (Algebra.adjoin A {t i}).restrictScalars k
    have hl : A ≤ B := fun a ha =>
      (Algebra.adjoin A {t i}).algebraMap_mem (⟨a,ha⟩ : A)
    have hx : t i ∈ B := Algebra.self_mem_adjoin_singleton A _
    have hb : Separates φ B := by
      obtain ⟨p,hm,hr,hd⟩ := hp.equation (mem_insert_self i I)
      let y : ↥(insert i I) → K := fun a => φ (t a)
      have hy : Function.Injective y := hi.comp Subtype.val_injective
      refine h.adjoin hm hr (hd.trans (Fintype.card_coe (insert i I)).symm) hy ?_
      intro j
      obtain ⟨g,hg',he,_⟩ := hg i (mem_insert_self _ _) j j.property
      exact ⟨g,hg',he⟩
    have hk : Moves φ B t I := by
      intro a ha b hb
      obtain ⟨g,hg',he,hf⟩ := hg a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
      have hh := hf i (fun h => hn (h.symm ▸ ha)) (fun h => hn (h.symm ▸ hb))
      exact ⟨g,hg'.adjoin hh,he,hf⟩
    obtain ⟨C,hc,ht,hu⟩ := ih hb ((hp.enlarge hl).remove hn hx) hk
    refine ⟨C,hl.trans hc,?_,hu⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hc hx
    exact ht _ hj

theorem Separates.injective [Nontrivial R] [Fintype ι] (h : Separates φ A)
    (hi : Function.Injective (φ ∘ t)) (hp : Descends A t univ) (hg : Moves φ A t univ)
    (ht : Algebra.adjoin k (Set.range t) = ⊤) : Function.Injective φ := by
  obtain ⟨B,_,hb,he⟩ := h.tower hi hp hg
  have hh : ⊤ ≤ B := by
    rw [← ht]
    exact Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩;exact hb i (mem_univ _))
  intro a b hab
  exact sub_eq_zero.mp (he _ (hh (show a-b ∈ (⊤ : Subalgebra k R) from trivial))
    (by rw [map_sub,hab,sub_self]))

end Septic.CurveIndex
