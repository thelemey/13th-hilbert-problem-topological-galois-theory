import Septic.CostSimple

/-! Записка 60. §4. Разрешение проективного масштаба по сумме обратных корней. -/
namespace Septic.Cost
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {u v : Fin m → M} {x y : Fin n → M}

noncomputable def invSum (x : Fin n → M) := ∑ i, (x i)⁻¹

theorem invSum_coeff (hx : ∀ i, x i ≠ 0) :
    (pointsPolynomial univ x).coeff 1 = -invSum x * (pointsPolynomial univ x).coeff 0 := by
  let f (i : Fin n) : M[X] := X-C (x i)
  have he : derivative (pointsPolynomial univ x) =
      ∑ i, (∏ j ∈ univ.erase i, f j) * derivative (f i) :=
    derivative_prod (s:=(univ : Finset (Fin n)).val) (f:=f)
  have hh : (pointsPolynomial univ x).coeff 1 =
      (derivative (pointsPolynomial univ x)).eval 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative];simp
  rw [hh,he,eval_finset_sum,invSum,← sum_neg_distrib,sum_mul,coeff_zero_eq_eval_zero]
  refine sum_congr rfl fun i _ => ?_
  have hi : pointsPolynomial univ x = (∏ j ∈ univ.erase i, f j) * f i :=
    (prod_erase_mul univ f (mem_univ i)).symm
  rw [hi,eval_mul,eval_mul,show derivative (f i) = 1 by simp [f],
    show (f i).eval 0 = -x i by simp [f],eval_one]
  field_simp [hx i]

theorem invSum_scale (x : Fin n → M) (c : M) :
    invSum (fun i => c*x i) = c⁻¹ * invSum x := by
  simp only [invSum,mul_inv,← mul_sum]

theorem Special.invSum_ne [CharZero M] (h : Special r u) (hr : 2 ≤ r) :
    invSum u + r ≠ 0 := by
  obtain _|j := m
  · simp [invSum,show r ≠ 0 by omega]
  have hn := h.nonzero (by omega) le_rfl
  have he := h.recurrence (show j < j+1 by omega)
  rw [rev_coeff u le_rfl,tsub_self] at hn
  rw [rev_coeff u le_rfl,tsub_self,rev_coeff u (by omega),show j+1-j=1 by omega,
    invSum_coeff (h.value_ne (by omega))] at he
  intro hz
  rw [eq_neg_of_add_eq_zero_left hz,neg_neg,mul_comm (r:M),mul_assoc] at he
  have hh : j+1 = r*(j+r) := by exact_mod_cast mul_left_cancel₀ hn he
  have := Nat.mul_le_mul_right (j+r) hr
  omega

end Septic.Cost
