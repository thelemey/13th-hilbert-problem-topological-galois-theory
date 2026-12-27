import Septic.CubicPole

/-! Записка 47. В полугруппе полярных порядков есть 2 и 3,
поэтому единственная возможная лакуна равна единице. -/
namespace Septic.Diagram
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {s a b c : F} {v : Valuation M ℤᵐ⁰}

theorem pole_product {n m : ℕ} (hx : SinglePole F v n x) (hy : SinglePole F v m y) :
    SinglePole F v (n+m) (x*y) := by
  refine ⟨mul_ne_zero hx.1 hy.1,?_,fun w hw hn => ?_⟩
  · rw [order_mul v hx.1 hy.1,hx.2.1,hy.2.1,Nat.cast_add,neg_add]
  · rw [map_mul]
    exact mul_le_one' (hx.2.2 w hw hn) (hy.2.2 w hw hn)

theorem poles_after_one (hx : SinglePole F v 2 x) (hy : SinglePole F v 3 y)
    (n : ℕ) (hn : 2 ≤ n) : ∃ t, SinglePole F v n t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n = 2
    · exact ⟨x,h2.symm ▸ hx⟩
    by_cases h3 : n = 3
    · exact ⟨y,h3.symm ▸ hy⟩
    obtain ⟨t,ht⟩ := ih (n-2) (by omega) (by omega)
    exact ⟨t*x,by simpa only [Nat.sub_add_cancel hn] using pole_product ht hx⟩

theorem CubicCover.genus_le [CharZero M] [IsAlgClosed F] (h : CubicCover x y s a b c)
    (hc : CurveField F M) (hb : Module.finrank F⟮x⟯ M ≤ 2) : gapGenus F M ≤ 1 := by
  obtain ⟨v,hv,hx,hy⟩ := h.single hc hb
  rw [hc.genus_eq hv]
  have hi : {n | IsGap F v n} ⊆ ({1} : Set ℕ) := by
    intro n hn
    obtain ⟨hp,he⟩ := hn
    have hh : ¬ 2 ≤ n := fun hle => he (poles_after_one hx hy n hle)
    exact Set.mem_singleton_iff.mpr (by omega)
  exact (Set.ncard_le_ncard hi (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

end Septic.Diagram
