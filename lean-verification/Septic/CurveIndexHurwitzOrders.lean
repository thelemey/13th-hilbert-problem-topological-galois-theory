import Septic.CurveIndexHurwitzFive
import Septic.CurveIndexHurwitzContainment
import Septic.CurveIndexCycleForms

/-! Записка 04. §5. Цикловые типы чётных перестановок и обе редукции по транзитивности. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {a b c g : Perm Label} {i j u v : Label}
open Threshold.Fano
open QuarticMotion
variable {r s t : A7}

theorem involution_edges (hr : orderOf r = 2) : TwoEdges r.val := by
  obtain ⟨i,hi⟩ := some_class r.val
  have hh := (isConj_iff_cycleType_eq.mp hi).symm.trans (representative_type i)
  have he := hr
  rw [← Subgroup.orderOf_coe,← lcm_cycleType,hh] at hr
  have hs := mem_alternatingGroup.mp r.property
  rw [sign_of_cycleType,hh] at hs
  refine ⟨?_,?_⟩
  · rw [← sum_cycleType,hh]
    exact (by decide +kernel : ∀ i, (classType i).lcm = 2 →
      (-1:ℤˣ)^((classType i).sum + (classType i).card) = 1 →
      (classType i).sum = 4) i hr hs
  rw [← pow_two,← he,← Subgroup.coe_pow,pow_orderOf_eq_one,Subgroup.coe_one]

theorem five_cycle_type (hs : orderOf s = 5) : s.val.cycleType = {5} := by
  obtain ⟨i,hi⟩ := some_class s.val
  have hh := (isConj_iff_cycleType_eq.mp hi).symm.trans (representative_type i)
  rw [← Subgroup.orderOf_coe,← lcm_cycleType,hh] at hs
  rw [hh]
  exact (by decide +kernel : ∀ i, (classType i).lcm = 5 → classType i = {5}) i hs

theorem two_five_product (hr : orderOf r = 2) (hs : orderOf s = 5)
    (ht : IsPretransitive (generatedPair r.val s.val) Label) : orderOf (r*s) = 7 := by
  rw [← Subgroup.orderOf_coe,Subgroup.coe_mul]
  exact (crossing ht).order_seven (involution_edges hr) (five_cycle_type hs)

theorem two_three_size (hr : orderOf r = 2) (hs : orderOf s = 3)
    (ht : IsPretransitive (generatedPair r.val s.val) Label) :
    Nat.card (generatedPair r.val s.val) ≤ Nat.card H := by
  have ha := involution_edges hr
  have hh := crossing ht
  rcases three_shapes hs with hb|hb
  · exact (hh.no_single ha hb).elim
  exact pair_size ha hb hh

end Septic.CurveIndex
