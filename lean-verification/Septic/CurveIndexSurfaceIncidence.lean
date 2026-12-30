import Septic.MotionsMatrixOffColumn
import Septic.MotionsIncidenceField

/-! Записка 04. §7. Исключение одного столбца в системе с произвольным числом переменных. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k M I J U : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A B : I × J → M} {z w : U → M} {H : J → MvPolynomial U k} {j : J}

def Meets (H : J → MvPolynomial U k) (A : I × J → M) (z : U → M) : Prop :=
  ∀ i, ∑ q, A (i,q) * aeval z (H q) = 0

omit [Fintype I] in
theorem Meets.recover (h : Meets H A z) (hj : aeval z (H j) ≠ 0) (i : I) :
    A (i,j) = -(∑ q ∈ univ.erase j, A (i,q) * aeval z (H q)) / aeval z (H j) := by
  have he := h i
  rw [← add_sum_erase _ _ (mem_univ j)] at he
  exact (eq_div_iff hj).mpr (eq_neg_of_add_eq_zero_left he)

omit [Fintype I] in
theorem Meets.same (h : Meets H A z) (hj : aeval z (H j) ≠ 0) (hb : Meets H B z)
    (he : ∀ i q, q ≠ j → B (i,q) = A (i,q)) : B = A := by
  funext p
  obtain ⟨i,q⟩ := p
  by_cases hq : q = j
  · subst q
    rw [h.recover hj,hb.recover hj]
    congr 2
    exact sum_congr rfl fun q hq => by rw [he i q (mem_erase.mp hq).1]
  exact he i q hq

omit [Fintype I] in
theorem Meets.in_field {D : IntermediateField k M}
    (h : Meets H A z) (hj : aeval z (H j) ≠ 0)
    (hd : ∀ p, offColumn A j p ∈ D) (hz : ∀ i, z i ∈ D) (p : I × J) : A p ∈ D := by
  let y (i) : D := ⟨z i,hz i⟩
  have hv (q) : aeval z (H q) ∈ D := by
    have he : D.val (aeval y (H q)) = aeval z (H q) := comp_aeval_apply y D.val _
    exact he ▸ (aeval y (H q)).property
  have ha (i : I) (q : J) (hq : q ≠ j) : A (i,q) ∈ D := hd (i,⟨q,hq⟩)
  obtain ⟨i,q⟩ := p
  by_cases hq : q = j
  · subst q
    rw [h.recover hj]
    exact D.div_mem (D.neg_mem (D.sum_mem fun u hmem =>
      D.mul_mem (ha i u (mem_erase.mp hmem).1) (hv u))) (hv j)
  exact ha i q hq

end Septic.CurveIndex
