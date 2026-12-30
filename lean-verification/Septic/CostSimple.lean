import Septic.CostSpecial

/-! Записка 60. §4. Простота оставшихся корней через дифференциальное уравнение для обратного многочлена. -/
namespace Septic.Cost
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {u v : Fin m → M} {x y : Fin n → M}

namespace Special

theorem differential (h : Special r u) :
    (1-X) * derivative (rev u) - C (r:M) * rev u =
      C (-((rev u).coeff m * ((m:M)+r))) * X^m := by
  have hd (j : ℕ) (hj : m < j) : (rev u).coeff j = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt (reverse_natDegree_le _) _
    simpa [pointsPolynomial] using hj
  ext j
  have he : (X * derivative (rev u)).coeff j = (rev u).coeff j * j := by
    obtain _|j := j
    · simp
    rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]
  rw [sub_mul,one_mul,coeff_sub,coeff_sub,he,coeff_derivative,coeff_C_mul,
    coeff_C_mul_X_pow]
  rcases lt_trichotomy j m with hl|rfl|hg
  · rw [h.recurrence hl,if_neg (by omega)];ring
  · rw [hd _ (by omega),if_pos rfl];ring
  rw [hd _ (by omega),hd j hg,if_neg (by omega)];ring

variable [CharZero M]

theorem simple (h : Special r u) (hr : 0 < r) (i : Fin m) :
    u i ≠ 1 ∧ (derivative (rev u)).eval (u i)⁻¹ ≠ 0 := by
  have hu := h.value_ne hr i
  have hz : (rev u).eval (u i)⁻¹ = 0 := by
    rw [rev_prod,eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp [mul_inv_cancel₀ hu])
  have he := congrArg (eval (u i)⁻¹) h.differential
  rw [eval_sub,eval_mul,eval_mul,hz,mul_zero,sub_zero,eval_sub,eval_one,eval_X,
    eval_mul,eval_C,eval_pow,eval_X] at he
  have hn := he.trans_ne (mul_ne_zero
    (neg_ne_zero.mpr (mul_ne_zero (h.nonzero hr le_rfl)
      (by exact_mod_cast (show m+r ≠ 0 by omega)))) (pow_ne_zero _ (inv_ne_zero hu)))
  exact ⟨fun hi => hn (by simp [hi]),right_ne_zero_of_mul hn⟩

theorem injective (h : Special r u) (hr : 0 < r) : Function.Injective u := by
  intro i j hij
  by_contra hn
  let f (a : Fin m) : M[X] := 1 - C (u a) * X
  have he : derivative (rev u) =
      ∑ a, (∏ b ∈ univ.erase a, f b) * derivative (f a) := by
    rw [rev_prod]
    exact derivative_prod (s:=(univ : Finset (Fin m)).val) (f:=f)
  apply (h.simple hr i).2
  rw [he,eval_finset_sum]
  refine sum_eq_zero fun a _ => ?_
  rw [eval_mul,eval_prod]
  apply mul_eq_zero_of_left
  by_cases ha : i = a
  · exact prod_eq_zero (mem_erase.mpr ⟨by exact ha ▸ Ne.symm hn,mem_univ j⟩)
      (by simp [f,← hij,mul_inv_cancel₀ (h.value_ne hr i)])
  exact prod_eq_zero (mem_erase.mpr ⟨ha,mem_univ i⟩)
    (by simp [f,mul_inv_cancel₀ (h.value_ne hr i)])

end Special

end Septic.Cost
