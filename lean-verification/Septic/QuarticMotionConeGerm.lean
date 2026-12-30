import Septic.QuarticMotionFormalInverse

/-! Записка 62. §6. Биекция формальных ростков, в том числе для прообраза конуса. -/
namespace Septic.QuarticMotion
open Finset MvPolynomial
open scoped Classical
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {J : Ideal A}
variable {q : Label → k} {p : Fin 3 → k} {u : k}
variable {x : Slot → A} {y : Label → A}

def sourceGerm (J : Ideal A) (q : Label → k) (p : Fin 3 → k) : Set (Slot → A) :=
  {x | inside J (x-algebraMap k A ∘ pack q p) ∧ inputEquations x}

def targetGerm (J : Ideal A) : Set (Label → A) := {y | inside J y ∧ y 0 = 0}

theorem maps_germ (hq : inputEquations (pack q p))
    (he : quartic (p 0) (p 1) (p 2) = factor q - Polynomial.C u) :
    Set.MapsTo centeredOutput (sourceGerm J q p) (targetGerm J) := by
  rintro x ⟨hx,hh⟩
  have hz : centeredOutput x 0 = 0 := sub_self _
  have hf : polySystem (tenEquations k) x = targetValues (centeredOutput x) := by
    rw [evaluate_ten]
    exact (system_iff hz).mpr ⟨hh,rfl⟩
  refine ⟨fun i => ?_,hz⟩
  by_cases hi : i = 0
  · rw [hi,hz]
    exact zero_mem _
  have hm : polySystem (tenEquations k) x (.inl i) -
      polySystem (tenEquations k) (algebraMap k A ∘ pack q p) (.inl i) ∈ J :=
    eval_congruent hx _
  rw [hf,system_center hq he] at hm
  simpa [targetValues,pack,hi] using hm

variable [CharZero k]

theorem cone_germ (hq : inputEquations (pack q p))
    (hn : ∀ i, q i ≠ 0) (hc : (univ.image q).card = 4)
    (he : quartic (p 0) (p 1) (p 2) = factor q - Polynomial.C u)
    (hj : IsNilpotent J) (C : Set (Label → A)) :
    Set.BijOn centeredOutput (sourceGerm J q p ∩ centeredOutput ⁻¹' C) (targetGerm J ∩ C) := by
  refine ⟨fun _ h => ⟨maps_germ hq he h.1,h.2⟩,?_,?_⟩
  · intro x hx z hz h
    obtain ⟨hy,hy'⟩ := maps_germ hq he hz.1
    exact (formal_inverse hq hn hc he hj hy hy').unique
      ⟨hx.1.1,hx.1.2,h⟩ ⟨hz.1.1,hz.1.2,rfl⟩
  rintro y ⟨⟨hy,hz⟩,hc'⟩
  obtain ⟨x,⟨hx,hh,hf⟩,_⟩ := formal_inverse hq hn hc he hj hy hz
  exact ⟨x,⟨⟨hx,hh⟩,show centeredOutput x ∈ C from hf.symm ▸ hc'⟩,hf⟩

end Septic.QuarticMotion
