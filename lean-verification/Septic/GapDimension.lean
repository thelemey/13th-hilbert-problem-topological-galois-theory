import Septic.GapSeparation

/-! Записка 45. Для независимого семейства с полюсами не выше D
размер семейства плюс число лакун до D(v) не превосходит deg D + 1. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}

variable {T : Finset ℕ} {D : Valuation M ℤᵐ⁰ → ℕ} {ι : Type} [Fintype ι] {u : ι → M}

theorem pole_le_iff : poleOrder v x ≤ n ↔ v x ≤ WithZero.exp (n:ℤ) := by
  by_cases hx : x = 0
  · subst x
    rw [map_zero]
    simp [poleOrder,placeOrder]
  have he := WithZero.exp_log (val_ne_zero v hx)
  rw [← he,WithZero.exp_le_exp]
  unfold poleOrder placeOrder
  omega

theorem pole_sum (hv : CurvePlace F v) (hu : ∀ i, poleOrder v (u i) ≤ n) (c : ι → F) :
    poleOrder v (∑ i, c i • u i) ≤ n := by
  apply pole_le_iff.mpr
  apply v.map_sum_le
  intro i _
  rw [Algebra.smul_def,map_mul]
  exact (mul_le_of_le_one_left (WithZero.zero_le _) (hv.2 _)).trans (pole_le_iff.mp (hu i))

theorem CurveField.gap_dimension [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (hv : CurvePlace F v) (hs : v ∈ S)
    (ht : ∀ j ∈ T, IsGap F v j ∧ j ≤ D v)
    (hd : ∀ w, CurvePlace F w → w ∉ S → D w = 0)
    (hi : LinearIndependent F u) (hu : ∀ w, CurvePlace F w → ∀ i, poleOrder w (u i) ≤ D w) :
    Fintype.card ι + T.card ≤ (∑ w ∈ S, D w) + 1 := by
  obtain ⟨B,hB,L,hL⟩ := h.separate_poles hv hs ht hd
  have hh : LinearIndependent F (fun i => L (u i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c he
    apply Fintype.linearIndependent_iff.mp hi c
    apply hL _ (fun w hw => pole_sum hw (hu w hw) c)
    simpa only [map_sum,map_smul] using he
  have he := hh.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_option,Fintype.card_coe] at he
  omega

theorem independent_orders (hv : CurvePlace F v) (hu : ∀ i, u i ≠ 0)
    (hi : Function.Injective (fun i => placeOrder v (u i))) : LinearIndependent F u := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hn
  let f (j : ι) := c j • u j
  have he (j) (hj : f j ≠ 0) : placeOrder v (f j) = placeOrder v (u j) := by
    unfold f at *
    rw [Algebra.smul_def] at hj ⊢
    rw [order_mul v (left_ne_zero_of_mul hj) (hu j),hv.constant_order,zero_add]
  have hd (j) (_ : j ∈ univ) (l) (_ : l ∈ univ) (hj : f j ≠ 0) (hl : f l ≠ 0)
      (hh : placeOrder v (f j) = placeOrder v (f l)) : j = l :=
    hi ((he j hj).symm.trans (hh.trans (he l hl)))
  obtain ⟨j,_,hj,hj'⟩ := single_order hd ⟨i,mem_univ _,smul_ne_zero hn (hu i)⟩
  exact val_ne_zero v hj (hj'.symm.trans ((congrArg v hc).trans (map_zero v)))

end Septic
