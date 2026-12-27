import Septic.KernelRows

/-! Записка 45. Если после замены строк над константами первые
m строк обращаются в нуль, а ненулевые порядки кратны e, то
порядок определителя не меньше me. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}

theorem sum_first_rows {m : ℕ} (hm : m ≤ n) (e : ℤ) :
    (∑ i : Fin n, if i.val < m then -e else 0) = -(m:ℤ)*e := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then -e else 0),← sum_filter]
  have he : (range n).filter (fun i => i < m) = range m := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he,sum_const,card_range,nsmul_eq_mul]
  ring

theorem det_row_bound {A : Matrix (Fin n) (Fin n) M} {m : ℕ} {e : ℤ}
    (hm : m ≤ n) (ha : A.det ≠ 0)
    (hi : ∀ i j, v (A i j) ≤ 1) (hs : ∀ i : Fin n, i.val < m → ∀ j, v (A i j) < 1)
    (hd : ∀ i j, e ∣ placeOrder v (A i j)) :
    m*e ≤ placeOrder v A.det := by
  let r (i : Fin n) : ℤ := if i.val < m then -e else 0
  have hh (i j) : v (A i j) ≤ WithZero.exp (r i + 0) := by
    rw [add_zero]
    by_cases h : i.val < m
    · rw [show r i = -e from if_pos h]
      by_cases hn : A i j = 0
      · rw [hn,map_zero]; exact WithZero.zero_le _
      have hl := (order_pos v hn).mpr (hs i h j)
      have hu := Int.le_of_dvd hl (hd i j)
      rw [← WithZero.exp_log (val_ne_zero v hn),WithZero.exp_le_exp]
      unfold placeOrder at hu
      omega
    · rw [show r i = 0 from if_neg h,WithZero.exp_zero]
      exact hi i j
  have hw := order_from_val ha (val_determinant A r (fun _ => 0) hh)
  rw [show ∑ i, r i = -(m:ℤ)*e from sum_first_rows hm e,sum_const_zero,add_zero,neg_mul,
    neg_neg] at hw
  exact hw

end Septic
