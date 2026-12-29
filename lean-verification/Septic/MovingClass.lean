import Septic.PlaceApprox
import Septic.PlaceSpan

/-! Записка 49, §7. В любом классе степени нуль есть дивизор, избегающий заданного конечного множества. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {x : M}
    {o w : Place F M} {S : Finset (Place F M)} {n : ℕ}
    [IsAlgClosed F] [CharZero M]

theorem principal_divisor (h : CurveField F M) (hx : x ≠ 0) :
    ∃ Z : Div0 F M, QuotientAddGroup.mk' (principal F M) Z = 0 ∧
      ∀ w : Place F M, Z.val w.val = placeOrder w.val x := by
  obtain ⟨S,hS,he⟩ := curve_product h.fg h.trdeg x
  let f := fun v : Valuation M ℤᵐ⁰ => if CurvePlace F v then placeOrder v x else 0
  have hf (w : Place F M) : f w.val = placeOrder w.val x := if_pos w.property
  have hm : f ∈ zeroCycles F M := by
    refine ⟨S,⟨fun v hv => ((hS v).mp hv).1,?_⟩,?_⟩
    · intro v hv
      unfold f at hv
      split at hv
      · exact (hS v).mpr ⟨by assumption,hv⟩
      exact (hv rfl).elim
    exact (sum_congr rfl fun v hv => hf ⟨v,((hS v).mp hv).1⟩).trans he
  exact ⟨⟨f,hm⟩,(QuotientAddGroup.eq_zero_iff _).mpr ⟨x,hx,fun v hv => hf ⟨v,hv⟩⟩,hf⟩

theorem move_pair (h : CurveField F M) (a b : Place F M) (S : Finset (Place F M)) :
    ∃ Z : Div0 F M, QuotientAddGroup.mk' (principal F M) Z = pairClass a b ∧
      ∀ w ∈ S, Z.val w.val = 0 := by
  obtain ⟨x,hx,hx'⟩ := prescribed_one h a S
  obtain ⟨y,hy,hy'⟩ := prescribed_one h b S
  obtain ⟨A,ha,hA⟩ := principal_divisor h (div_ne_zero hx hy)
  refine ⟨pairDiv a b - A,by rw [map_sub,ha,sub_zero];rfl,?_⟩
  intro w hw
  change atom a w.val - atom b w.val - A.val w.val = 0
  rw [hA,order_div _ hx hy,hx' w hw,hy' w hw,sub_self]

theorem move_class (h : CurveField F M) (z : Pic0 F M) (S : Finset (Place F M)) :
    ∃ Z : Div0 F M, QuotientAddGroup.mk' (principal F M) Z = z ∧
      ∀ w ∈ S, Z.val w.val = 0 := by
  obtain ⟨v,hv⟩ := h.has_place
  refine QuotientAddGroup.induction_on z ?_
  intro Z
  obtain ⟨ι,hi,a,he⟩ := span_pairs Z ⟨v,hv⟩
  letI := hi
  choose D hD hd using fun i => move_pair h (a i) ⟨v,hv⟩ S
  refine ⟨∑ i, Z.val (a i).val • D i,?_,?_⟩
  · change _ = QuotientAddGroup.mk' (principal F M) Z
    conv_rhs => rw [he]
    simp only [map_sum,map_zsmul,hD,pairClass]
  intro w hw
  change (zeroCycles F M).subtype _ w.val = 0
  rw [map_sum,sum_apply]
  apply sum_eq_zero
  intro i _
  rw [map_zsmul,Pi.smul_apply,show (zeroCycles F M).subtype (D i) w.val = 0 from hd i w hw,
    smul_zero]

end Septic.Pic
