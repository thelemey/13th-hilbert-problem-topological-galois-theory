import Septic.HasseChangeBasis
import Mathlib.RingTheory.MvPolynomial.Tower

/-! Записка 61. §6. Независимость координат точки общего сечения в аффинной карте. -/
namespace Septic.Motions
open Finset MvPolynomial IntermediateField
open scoped Classical IntermediateField
variable {k M I J : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A : I × J → M} {z w : I → M} {H : J → MvPolynomial I k} {j : J}

def Incident (H : J → MvPolynomial I k) (A : I × J → M) (z : I → M) : Prop :=
  ∀ i, ∑ q, A (i,q) * aeval z (H q) = 0

noncomputable def exchangeColumn (A : I × J → M) (j : J) (z : I → M) (p : I × J) : M :=
  if p.2 = j then z p.1 else A p

omit [Fintype I] in
theorem Incident.recover (h : Incident H A z) (hj : aeval z (H j) ≠ 0) (i : I) :
    A (i,j) = -(∑ q ∈ univ.erase j, A (i,q) * aeval z (H q)) / aeval z (H j) := by
  have he := h i
  rw [← add_sum_erase _ _ (mem_univ j)] at he
  exact (eq_div_iff hj).mpr (eq_neg_of_add_eq_zero_left he)

omit [Fintype I] in
theorem Incident.in_field (h : Incident H A z) (hj : aeval z (H j) ≠ 0) (p : I × J) :
    A p ∈ adjoin k (Set.range (exchangeColumn A j z)) := by
  let L := adjoin k (Set.range (exchangeColumn A j z))
  have hz (i : I) : z i ∈ L := by
    exact subset_adjoin _ _ ⟨(i,j),by simp [exchangeColumn]⟩
  let u (i : I) : L := ⟨z i,hz i⟩
  have hv (q : J) : aeval z (H q) ∈ L := by
    have he : L.val (aeval u (H q)) = aeval z (H q) := comp_aeval_apply u L.val _
    exact he ▸ (aeval u (H q)).property
  have hu (i : I) (q : J) (hq : q ≠ j) : A (i,q) ∈ L :=
    subset_adjoin _ _ ⟨(i,q),by simp [exchangeColumn,hq]⟩
  obtain ⟨i,q⟩ := p
  by_cases hq : q = j
  · subst q
    rw [h.recover hj]
    exact L.div_mem (L.neg_mem (L.sum_mem fun u hmem =>
      L.mul_mem (hu i u (mem_erase.mp hmem).1) (hv u))) (hv j)
  exact hu i q hq

theorem Incident.exchange (h : Incident H A z) (hj : aeval z (H j) ≠ 0)
    (hi : AlgebraicIndependent k A) : AlgebraicIndependent k (exchangeColumn A j z) :=
  HasseWitt.independent_generators hi (h.in_field hj)

theorem Incident.independent (h : Incident H A z) (hj : aeval z (H j) ≠ 0)
    (hi : AlgebraicIndependent k A) : AlgebraicIndependent k z := by
  have hx := (h.exchange hj hi).comp (fun i => (i,j)) (fun _ _ he => congrArg Prod.fst he)
  simpa only [Function.comp_def,exchangeColumn,if_true] using hx

end Septic.Motions
