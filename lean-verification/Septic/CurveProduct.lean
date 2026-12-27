import Septic.PlaceInverse

/-! Записки 45–46. Формула произведения для произвольной
функции и конечность носителя её главного дивизора. -/
namespace Septic
open Polynomial IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M] {x : M}

open Finset
variable [IsAlgClosed F] [CharZero M]

theorem curve_product (hg : (⊤ : IntermediateField F M).FG)
    (ht : Algebra.trdeg F M = 1) (x : M) :
    ∃ S : Finset (Valuation M ℤᵐ⁰),
      (∀ v, v ∈ S ↔ CurvePlace F v ∧ placeOrder v x ≠ 0) ∧
      ∑ v ∈ S, placeOrder v x = 0 := by
  classical
  by_cases hx : IsAlgebraic F x
  · have hh : x ∈ algebraicClosure F M := mem_algebraicClosure_iff.mpr hx
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F M)] at hh
    obtain ⟨a,rfl⟩ := mem_bot.mp hh
    exact ⟨∅,fun v => iff_of_false (notMem_empty v)
      (fun he => he.2 (he.1.constant_order a)),sum_empty⟩
  have hn : x ≠ 0 := by rintro rfl; exact hx isAlgebraic_zero
  have hf := finite_parameter hg ht hx
  obtain ⟨S,hS,hs⟩ := zero_divisor hx hf
  obtain ⟨T,hT,ht'⟩ := pole_divisor hx hf
  have he (v) : v ∈ S ↔ CurvePlace F v ∧ 0 < placeOrder v x := by rw [hS,order_pos v hn]
  have hd : Disjoint S T := by
    refine disjoint_left.mpr fun v ha hb => ?_
    exact ((he v).mp ha).2.not_gt ((hT v).mp hb).2
  refine ⟨S ∪ T,fun v => ?_,?_⟩
  · rw [mem_union,he,hT,← and_or_left,ne_iff_lt_or_gt,or_comm]
  · rw [sum_union hd,hs,ht',add_neg_cancel]

theorem curve_product_on (hg : (⊤ : IntermediateField F M).FG)
    (ht : Algebra.trdeg F M = 1) (x : M) {S : Finset (Valuation M ℤᵐ⁰)}
    (hs : ∀ v ∈ S, CurvePlace F v)
    (hc : ∀ v, CurvePlace F v → placeOrder v x ≠ 0 → v ∈ S) :
    ∑ v ∈ S, placeOrder v x = 0 := by
  obtain ⟨T,hT,he⟩ := curve_product hg ht x
  have hsub : T ⊆ S := by
    intro v hv
    obtain ⟨hv',hh⟩ := (hT v).mp hv
    exact hc v hv' hh
  exact (sum_subset hsub (fun v hv hn =>
    Classical.byContradiction fun hh => hn ((hT v).mpr ⟨hs v hv,hh⟩))).symm.trans he

end Septic
