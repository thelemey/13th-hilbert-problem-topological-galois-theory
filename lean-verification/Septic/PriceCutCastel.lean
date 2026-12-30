import Septic.PriceCutPeak
import Septic.PriceCutFinite
import Septic.PriceCutEquation
import Septic.PriceCastelRank
import Septic.PriceLinearized

/-! Записка 58. §8. Оценка Кастельнуово и степень одного пучка в поле инцидентности. -/
namespace Septic.Price
open Finset MvPolynomial IntermediateField Module
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {U : IntermediateField k M}
    {n : ℕ} {f : Fin n → U} {t : Fin n → M} {q : Fin n}

set_option maxHeartbeats 850000 in
theorem cut_castel [IsAlgClosed k] [CharZero M] {r : ℕ}
    (hc : CurveField k U) (ht : AlgebraicIndependent U t) (hm : adjoin U (Set.range t) = ⊤)
    (hg : adjoin k (Set.range f) = ⊤) (ha : Transcendental k (f q))
    (hr : 2 ≤ r) (hw : r+1 ≤ finrank k (cutSpan k f)) :
    ∃ z ∈ cutSpan k f, Transcendental k z ∧
      (∀ a ∈ cutSpan k f, ∀ w : Point k U, w.val a ≤ max 1 (w.val z)) ∧
      2 * gapGenus k U ≤ castelFormula (finrank k⟮z⟯ U) r := by
  let P := adjoin k (Set.range (cutCoords t f))
  have hi := cut_independent ht ha
  letI := cut_finite hc ht hm hi
  obtain ⟨z,hz,hs⟩ := cut_peak hc f
  obtain ⟨S,hS,hT⟩ := hc.support {z,1}
  have hz' := hT z (by simp)
  have ho := hT 1 (by simp)
  have hd := pole_degree hi hc (cut_monic f) (cut_equation f ht) hs hS hz'
  rw [cut_composite f hm,IntermediateField.finrank_top'] at hd
  have hn : mapDegree S id z ≠ 0 := hd.trans_ne (show 0 < finrank P M from finrank_pos).ne'
  have hu : Transcendental k z := by
    obtain ⟨w,hw,hm⟩ : ∃ w ∈ S, placeOrder w z ≠ 0 := by
      by_contra! hh
      exact hn (sum_eq_zero (fun w hw => by simp [poleOrder,hh w hw]))
    exact (hS w hw).transcendental hm
  let D := shifted k z 1
  have hv (w : Point k U) : WithZero.exp (D w.val) = max 1 (w.val z) := by
    rw [show D = shifted k z 1 from rfl,shifted_value one_ne_zero,map_one,one_mul]
  have hD : Degree k D (finrank P M) :=
    ⟨S,shifted_support hS hz' ho,(shifted_degree hc hS ho z).trans (congrArg Nat.cast hd)⟩
  have he (w : Point k U) : Size (cutPolynomial f) w.val (WithZero.exp (D w.val)) :=
    by rw [hv w];exact hs w
  have hl : cutSpan k f ≤ divisorSpace k D := cutSpan_le fun i w => (he w).1 i
  refine ⟨z,hz,hu,fun a h w => (hl h w).trans_eq (hv w),?_⟩
  obtain ⟨v,hv'⟩ := hc.has_place
  letI := (jump_dimension hc hD (le_refl _) ⟨v,hv'⟩).1
  rw [← hc.degree hS hz' hu,hd]
  exact castel_rank hc hD hi (cut_monic f) (cut_equation f ht) he
    (cut_primitive hc ht hm hg ha) hr (hw.trans (Submodule.finrank_mono hl))

end Septic.Price
