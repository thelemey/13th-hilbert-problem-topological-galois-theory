import Septic.PlaceClass

/-! Записка 49, §7. Нижней оценки порядков дивизором степени нуль достаточно для точного равенства. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {x : M}

theorem orders_eq [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (Z : Div0 F M) (hle : ∀ v, CurvePlace F v → Z.val v ≤ placeOrder v x)
    (hv : CurvePlace F v) : Z.val v = placeOrder v x := by
  obtain ⟨S,hS,_⟩ := Z.property
  obtain ⟨T,hT,_⟩ := curve_product h.fg h.trdeg x
  let U := insert v (S ∪ T)
  have hc : Support F Z.val U := by
    refine ⟨?_,fun w hw => mem_insert_of_mem (mem_union_left _ (hS.cover w hw))⟩
    intro w hw
    rcases mem_insert.mp hw with rfl|hu
    · exact hv
    exact (mem_union.mp hu).elim (hS.valid w) (fun ht => ((hT w).mp ht).1)
  have ht : Supported F U x := fun w hw he =>
    mem_insert_of_mem (mem_union_right _ ((hT w).mpr ⟨hw,he⟩))
  by_contra hn
  have hh : ∑ w ∈ U, Z.val w < ∑ w ∈ U, placeOrder w x :=
    sum_lt_sum (fun w hw => hle w (hc.valid w hw)) ⟨v,mem_insert_self _ _,lt_of_le_of_ne (hle v hv) hn⟩
  rw [total Z hc,h.sum hc.valid ht] at hh
  exact lt_irrefl _ hh

theorem principal_of_le [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (Z : Div0 F M) (hx : x ≠ 0) (hle : ∀ v, CurvePlace F v → Z.val v ≤ placeOrder v x) :
    QuotientAddGroup.mk' (principal F M) Z = 0 :=
  (QuotientAddGroup.eq_zero_iff Z).mpr ⟨x,hx,fun _ hv => orders_eq h Z hle hv⟩

theorem pairClass_injective [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (hg : 0 < gapGenus F M) (c : Place F M) :
    Function.Injective (fun a => pairClass a c) := by
  intro a b he
  by_contra hn
  apply pairClass_ne h hg hn
  rw [← pairClass_add a c b,show pairClass a c = pairClass b c from he,pairClass_add,pairClass_self]

end Septic.Pic
