import Septic.CostNewton

/-! Записка 60. §4. Равенство первых степенных сумм определяет старшие коэффициенты. -/
namespace Septic.Cost
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {u v : Fin m → M} {x y : Fin n → M}

def Moments (m : ℕ) (x : Fin n → M) : Prop :=
  ∀ j : Fin m, ∑ i, x i ^ (j.val+1) = 0

theorem Moments.scale (h : Moments m x) (c : M) : Moments m (fun i => c*x i) := by
  intro j
  simp only [mul_pow,← mul_sum,h j,mul_zero]

variable [CharZero M]

theorem Moments.coeff (h : Moments m x) {j : ℕ} (hj : 0 < j) (hm : j ≤ m) (hn : j ≤ n) :
    (pointsPolynomial univ x).coeff (n-j) = 0 := by
  obtain _|j := j
  · omega
  rw [← rev_coeff x hn]
  have he := newton x j
  rw [sum_eq_zero (fun i _ => mul_eq_zero_of_right _ (h ⟨j-i,by omega⟩)),neg_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero j)

theorem eq_of_moments (h : ∀ j : Fin n, ∑ i, x i ^ (j.val+1) = ∑ i, y i ^ (j.val+1)) :
    pointsPolynomial univ x = pointsPolynomial univ y := by
  have he (j : ℕ) (hj : j ≤ n) : (rev x).coeff j = (rev y).coeff j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      obtain _|j := j
      · rw [rev_zero,rev_zero]
      apply mul_right_cancel₀ (show (j:M)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero j)
      rw [newton,newton]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have hl := mem_range.mp hi
      rw [ih i hl (by omega)]
      exact congrArg (_ * ·) (h ⟨j-i,by omega⟩)
  ext j
  by_cases hj : j ≤ n
  · have hh := he (n-j) (by omega)
    rw [rev_coeff x (by omega),rev_coeff y (by omega),Nat.sub_sub_self hj] at hh
    exact hh
  have hd (z : Fin n → M) : (pointsPolynomial univ z).natDegree < j := by
    simpa [pointsPolynomial] using Nat.lt_of_not_ge hj
  rw [coeff_eq_zero_of_natDegree_lt (hd x),coeff_eq_zero_of_natDegree_lt (hd y)]

theorem label_moments (hi : Function.Injective x)
    (h : ∀ j : Fin n, ∑ i, x i ^ (j.val+1) = ∑ i, y i ^ (j.val+1)) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, y (e i) = x i := by
  have hr (i : Fin n) : ∃ j, y j = x i := by
    have hz : (pointsPolynomial univ x).eval (x i) = 0 := by
      rw [pointsPolynomial,eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    rw [eq_of_moments h,pointsPolynomial,eval_prod,prod_eq_zero_iff] at hz
    obtain ⟨j,_,hj⟩ := hz
    exact ⟨j,by symm;simpa [sub_eq_zero] using hj⟩
  choose e he using hr
  have hj : Function.Injective e := fun i j hij =>
    hi (by rw [← he i,← he j,hij])
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp hj),he⟩

theorem Moments.all_zero (h : Moments n x) : ∀ i, x i = 0 := by
  intro i
  have he : pointsPolynomial univ x = pointsPolynomial univ (0 : Fin n → M) := by
    apply eq_of_moments
    intro j
    rw [h j]
    simp
  have hz : (pointsPolynomial univ x).eval (x i) = 0 := by
    rw [pointsPolynomial,eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  rw [he,pointsPolynomial,eval_prod] at hz
  obtain ⟨a,_,ha⟩ := prod_eq_zero_iff.mp hz
  simpa using ha

end Septic.Cost
