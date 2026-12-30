import Septic.CostFactors

/-! Записка 60. §3. Делимость порядков и точное достижение максимума первыми сомножителями. -/
namespace Septic.Cost
open Finset Subgroup
open scoped Classical
variable {A : Type} [CommGroup A] [Finite A] {ι : Type} [Fintype ι]
    {q d n : ℕ} {m l : ι → ℕ} {S : Finset ι}

variable {w : Fin n → ℕ} [∀ i, NeZero (w i)]

def headOrder (w : Fin n → ℕ) (d : ℕ) := ∏ i ∈ first n d, w i

omit [Finite A] [∀ i, NeZero (w i)] in
theorem product_order (e : A ≃* Cycles w) (d : ℕ) :
    headOrder w d * tailOrder w d = Nat.card A := by
  rw [headOrder,tailOrder,prod_mul_prod_compl,Nat.card_congr e.toEquiv,cycles_card]

theorem tail_positive (w : Fin n → ℕ) [∀ i, NeZero (w i)] (d : ℕ) :
    0 < tailOrder w d := prod_pos fun i _ => NeZero.pos (w i)

theorem order_factor (e : A ≃* Cycles w) (hw : ∀ i j, i ≤ j → w j ∣ w i)
    (B : Subgroup A) (hr : Group.rank B ≤ d) : Nat.card B ∣ headOrder w d := by
  apply Nat.dvd_of_mul_dvd_mul_right (tail_positive w d)
  rw [product_order e,← B.card_mul_index]
  exact Nat.mul_dvd_mul_left _ (invariant_factor e hw B hr)

theorem maximum_order (e : A ≃* Cycles w) (hw : ∀ i j, i ≤ j → w j ∣ w i) (d : ℕ) :
    IsGreatest {r | ∃ B : Subgroup A, Group.rank B ≤ d ∧ Nat.card B = r}
      (headOrder w d) := by
  let B := ((dropCycles w (first n d)).comp e.toMonoidHom).ker
  have he : B.index = tailOrder w d := drop_index e _
  refine ⟨⟨B,(drop_rank e _).trans ((first_size n d).trans_le (min_le_right _ _)),?_⟩,?_⟩
  · apply Nat.eq_of_mul_eq_mul_right (tail_positive w d)
    rw [product_order e,← he,B.card_mul_index]
  rintro _ ⟨H,hH,rfl⟩
  have hp : 0 < headOrder w d := prod_pos fun i _ => NeZero.pos _
  exact Nat.le_of_dvd hp (order_factor e hw H hH)

end Septic.Cost
