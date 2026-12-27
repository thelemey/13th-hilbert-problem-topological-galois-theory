import Septic.HamiltonPoints

/-! Записка 44, §2. В ненулевой редукции остаются хотя бы четыре
различных значения. Вместо определителя Вандермонда используем
кубический многочлен, выделяющий одно ненулевое значение. -/
namespace Septic
open Finset
variable {M : Type} [Field M] [CharZero M] {x : Label → M}

theorem Hamilton.separate (h : Hamilton x) {i : Label} (hi : x i ≠ 0)
    {b c : M} (hb : x i ≠ b) (hc : x i ≠ c) :
    ∃ j, x j ≠ x i ∧ x j ≠ b ∧ x j ≠ c := by
  classical
  by_contra! he
  let f (z : M) := z*(z-b)*(z-c)
  have hz : ∑ j, f (x j) = 0 := by
    have hu (z : M) : f z = z^3 - (b+c)*z^2 + b*c*z := by unfold f; ring
    simp only [hu,sum_add_distrib,sum_sub_distrib,← mul_sum,h.1,h.2.1,h.2.2,
      mul_zero,sub_zero,add_zero]
  let s := univ.filter (fun j => x j = x i)
  have hn : 0 < s.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have ha : ∑ j, f (x j) = (s.card : M)*f (x i) := by
    rw [← sum_add_sum_compl s]
    have h₁ : ∑ j ∈ s, f (x j) = (s.card : M)*f (x i) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun j hj => congrArg f (mem_filter.mp hj).2
    rw [h₁,add_eq_left]
    apply sum_eq_zero
    intro j hj
    have hn' : x j ≠ x i := fun e => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,e⟩)
    by_cases h' : x j = b
    · simp [f,h']
    · simp [f,he j hn' h']
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    (mul_ne_zero (mul_ne_zero hi (sub_ne_zero.mpr hb)) (sub_ne_zero.mpr hc)) (ha.symm.trans hz)

theorem Hamilton.four (h : Hamilton x) {i : Label} (hi : x i ≠ 0) :
    ∃ j k l, x j ≠ x i ∧ x k ≠ x i ∧ x k ≠ x j ∧ x l ≠ x i ∧ x l ≠ x j ∧ x l ≠ x k := by
  obtain ⟨j,hj,_,_⟩ := h.separate hi hi hi
  obtain ⟨k,hk,hkj,_⟩ := h.separate hi hj.symm hj.symm
  obtain ⟨l,hl,hlj,hlk⟩ := h.separate hi hj.symm hk.symm
  exact ⟨j,k,l,hj,hk,hkj,hl,hlj,hlk⟩

end Septic
