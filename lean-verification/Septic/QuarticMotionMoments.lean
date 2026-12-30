import Septic.HamiltonFour

/-! Записка 62. §3. Интерполяция конечного набора значений по моментам с повторяющимися метками. -/
namespace Septic.QuarticMotion
open Polynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}

theorem moments_product (x : Label → M) (p : M → M) (s : Finset M)
    (h : ∀ j : ℕ, j ≤ s.card → ∑ i, p (x i) * x i ^ j = 0) :
    ∑ i, p (x i) * ∏ a ∈ s, (x i - a) = 0 := by
  induction s using Finset.induction_on generalizing p with
  | empty => simpa using h 0 (Nat.zero_le _)
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha] at h
    simp only [prod_insert ha,← mul_assoc]
    apply ih (fun z => p z * (z-a))
    intro j hj
    have he (z : M) : p z * (z-a) * z^j = p z * z^(j+1) - a * (p z * z^j) := by ring
    simp only [he,sum_sub_distrib,← mul_sum,h (j+1) (by omega),h j (by omega),mul_zero,sub_zero]

theorem vanish_on [CharZero M] (h : ∀ i, p (x i) ≠ 0 → x i ∈ s)
    (hm : ∀ j : ℕ, j < s.card → ∑ i, p (x i) * x i ^ j = 0) (i : Label) :
    p (x i) = 0 := by
  by_contra hn
  have hi := h i hn
  let T := s.erase (x i)
  have he := moments_product x p T (fun j hj => hm j (hj.trans_lt (card_erase_lt_of_mem hi)))
  let I := univ.filter (fun j => x j = x i)
  have hc : 0 < I.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  let F (z : M) := p z * ∏ a ∈ T, (z-a)
  have hh : ∑ j, F (x j) = (I.card : M) * F (x i) := by
    rw [← sum_add_sum_compl I]
    have hl : ∑ j ∈ I, F (x j) = (I.card : M)*F (x i) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun j hj => congrArg F (mem_filter.mp hj).2
    rw [hl,add_eq_left]
    apply sum_eq_zero
    intro j hj
    have hd : x j ≠ x i := fun e => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,e⟩)
    by_cases hz : p (x j) = 0
    · simp [F,hz]
    have hu : x j ∈ T := mem_erase.mpr ⟨hd,h j hz⟩
    exact mul_eq_zero_of_right _ (prod_eq_zero hu (sub_self _))
  have hu : F (x i) ≠ 0 := mul_ne_zero hn (prod_ne_zero_iff.mpr fun a ha =>
    sub_ne_zero.mpr (mem_erase.mp ha).1.symm)
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hc.ne') hu) (hh.symm.trans he)

end Septic.QuarticMotion
