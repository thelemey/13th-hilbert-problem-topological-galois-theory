import Septic.DoubleLabel
import Septic.FourRepeated

/-! Записка 46. Перенос второго удвоения в координаты первого. -/
namespace Septic
open Polynomial Finset IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : Label → M}
    {a b : M} {i j l : Label} {A : Finset Label}


theorem ProjectivePair.same_label (h : ProjectivePair t x) (ht : t i = t j) :
    x i = x j := by
  obtain ⟨a,b,c,d,hd,he⟩ := h
  apply mul_left_cancel₀ (he.finite hd i)
  rw [he i,ht,he j]

theorem Hamiltonian.nonconstant (h : Hamiltonian t) (ht : t i ≠ t j) : HasHamilton t := by
  obtain ⟨_,a,b,c,d,hd,hn,hx,_⟩ := h
  have he : ProjectivePair t (fractional a b c d ∘ t) := ProjectivePair.fraction hd hn (fun _ => rfl)
  refine ⟨_,hx,?_,he.symm⟩
  by_contra! hz
  exact ht (he.symm.same_label ((hz i).trans (hz j).symm))

theorem swap_double (ht : Set.InjOn t {m | m ≠ l}) (hi : i ≠ l)
    (hj : j ≠ l) (hji : j ≠ i) (h : ProjectivePair (duplicate t l i) x)
    (hy : Hamiltonian (duplicate t l j)) :
    x l = x i ∧ HasHamilton (duplicate x l j) := by
  have he : ProjectivePair (duplicate t l j) (duplicate x l j) := by
    obtain ⟨a,b,c,d,hd,hg⟩ := h
    refine ⟨a,b,c,d,hd,fun m => ?_⟩
    by_cases hm : m = l
    · simpa only [duplicate,if_neg hj,if_pos hm] using hg j
    · simpa only [duplicate,if_neg hm] using hg m
  refine ⟨h.same_label (by simp [duplicate,hi]),(hy.pullback he.symm).nonconstant
    (i := j) (j := i) ?_⟩
  intro hh
  have hu := he.symm.same_label hh
  simp only [duplicate,if_neg hi,if_neg hj] at hu
  exact hji (ht hj hi hu)

end Septic
