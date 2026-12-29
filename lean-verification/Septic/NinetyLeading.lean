import Septic.NinetyValue

/-! Записка 52. Старший коэффициент полинома как значение частного над бесконечностью. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}

theorem power_ratio (hx : 1 < w.val x) {i n : ℕ} (hi : i < n) :
    Value w (x^i/x^n) 0 := by
  have hn : x ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_lt hi
  have hu := vpow (vinv hx) (m+1)
  rw [zero_pow (by omega : m+1 ≠ 0),inv_pow] at hu
  rw [Nat.add_assoc,pow_add,← div_div,div_self (pow_ne_zero _ hn),one_div]
  exact hu

theorem leading_value (hx : 1 < w.val x) (P : k[X]) (n : ℕ) (hd : P.natDegree ≤ n) :
    Value w (aeval x P/x^n) (P.coeff n) := by
  have hn : x ≠ 0 := by rintro rfl; simp at hx
  rw [aeval_def,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd),sum_range_succ,add_div,
    mul_div_cancel_right₀ _ (pow_ne_zero n hn),div_eq_mul_inv,Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  have hu : Value w (∑ i ∈ range n, algebraMap k M (P.coeff i)*x^i/x^n) 0 := by
    suffices ∀ S : Finset ℕ, (∀ i ∈ S, i < n) →
        Value w (∑ i ∈ S, algebraMap k M (P.coeff i)*x^i/x^n) 0 from
      this _ fun _ hi => mem_range.mp hi
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; rw [sum_empty]; exact vzero _
    | @insert i T hi ih =>
      intro hl
      rw [sum_insert hi,mul_div_assoc]
      have hv := vmul (value_const w (P.coeff i)) (power_ratio hx (hl i (mem_insert_self _ _)))
      simpa using vadd hv (ih fun j hj => hl _ (mem_insert_of_mem hj))
  simpa using vadd hu (value_const w (P.coeff n))

theorem quadratic_bound (hx : 1 < w.val x) (P : k[X]) (hu : Value w (aeval x P/x^2) a) :
    P.natDegree ≤ 2 ∧ P.coeff 2 = a := by
  have hn : x ≠ 0 := by rintro rfl; simp at hx
  have hd : P.natDegree ≤ 2 := by
    by_contra! hh
    have hv := vmul hu (power_ratio hx hh)
    rw [show aeval x P / x^2 * (x^2 / x^P.natDegree) = aeval x P / x^P.natDegree by field_simp,mul_zero] at hv
    have he := unique (leading_value hx P _ le_rfl) hv
    rw [coeff_natDegree] at he
    rw [leadingCoeff_eq_zero.mp he,natDegree_zero] at hh
    omega
  exact ⟨hd,unique (leading_value hx P 2 hd) hu⟩

end Septic.Ninety
