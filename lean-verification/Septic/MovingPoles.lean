import Septic.FiniteGaps

/-! Записка 45. Перенос полюсов из одной точки в заданный слой
делением на степень функции. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}

variable {w : Valuation M ℤᵐ⁰} {r : M} {m : ℕ}

theorem order_power (w : Valuation M ℤᵐ⁰) (r : M) (m : ℕ) :
    placeOrder w (r^m) = (m:ℤ)*placeOrder w r := by
  simpa only [zpow_natCast] using order_zpow w r m

theorem SinglePole.move (hp : SinglePole F v g x) (hw : CurvePlace F w)
    (hr : r ≠ 0) (ho : placeOrder v r = -(n:ℤ)) (hg : g ≤ m*n) :
    poleOrder w (x/r^m) ≤ m * (placeOrder w r).toNat := by
  unfold poleOrder
  rw [order_div w hp.1 (pow_ne_zero _ hr),order_power]
  by_cases he : w = v
  · subst w
    rw [hp.2.1,ho,mul_neg,← Nat.cast_mul]
    omega
  have hh := order_nonneg _ (hp.2.2 _ hw he)
  have he' : (m:ℤ) * placeOrder w r ≤ (m:ℤ) * (placeOrder w r).toNat :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [← Nat.cast_mul] at he'
  omega

variable {T R : Finset ℕ}
theorem CurveField.move_gaps [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (hv : CurvePlace F v) (hw : CurvePlace F w) (hs : w ∈ S)
    (hr : r ≠ 0) (ho : placeOrder v r = -(n:ℤ))
    (hm : ∀ j ∈ T, IsGap F w j ∧ j ≤ m * (placeOrder w r).toNat)
    (hR : ∀ j, IsGap F v j → j ∈ R)
    (hd : ∀ t, CurvePlace F t → t ∉ S → (placeOrder t r).toNat = 0)
    (he : ∑ t ∈ S, (placeOrder t r).toNat = n) : T.card ≤ R.card := by
  classical
  let B := range (m*n + 1) \ R
  have hh (i : ↥B) : ¬ IsGap F v i.val := mt (hR _) (mem_sdiff.mp i.property).2
  choose u hu using fun i : ↥B => not_gap (hh i)
  let a (i : ↥B) := u i / r^m
  have hi : LinearIndependent F a := by
    refine independent_orders hv (fun i => div_ne_zero (hu i).1 (pow_ne_zero _ hr)) ?_
    have ha (i : ↥B) : placeOrder v (a i) = -(i.val:ℤ) - placeOrder v (r^m) := by
      unfold a
      rw [order_div _ (hu i).1 (pow_ne_zero _ hr),(hu i).2.1]
    intro i j hij
    simp only [ha,sub_left_inj,neg_inj,Nat.cast_inj] at hij
    exact Subtype.ext hij
  let D (t) := m * (placeOrder t r).toNat
  have hn (t) (ht : CurvePlace F t) (ht' : t ∉ S) : D t = 0 := by simp [D,hd t ht ht']
  have hb (t) (ht : CurvePlace F t) (i : ↥B) : poleOrder t (a i) ≤ D t :=
    (hu i).move ht hr ho (Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp i.property).1))
  have hl := h.gap_dimension hw hs hm hn hi hb
  have hD : ∑ t ∈ S, D t = m*n := by simp only [D,← mul_sum,he]
  rw [hD,Fintype.card_coe] at hl
  have hh' : (range (m*n+1)).card ≤ B.card + R.card := card_le_card_sdiff_add_card
  rw [card_range] at hh'
  omega

end Septic
