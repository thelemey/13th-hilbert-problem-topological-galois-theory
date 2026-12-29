import Septic.IntegralCoordinates

/-! Записка 51. Четыре различные ненулевые старшие константы, три из них вне любой указанной метки. -/
namespace Septic.Parameters
open Finset
variable {M : Type} [Field M] [CharZero M] {x : Label → M}

theorem separate_nonzero (h : Hamilton x) {i : Label} (hi : x i ≠ 0)
    {b c : M} (hb : x i ≠ b) (hc : x i ≠ c) :
    ∃ j, x j ≠ 0 ∧ x j ≠ x i ∧ x j ≠ b ∧ x j ≠ c := by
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
    by_cases h₀ : x j = 0
    · simp [f,h₀]
    by_cases h' : x j = b
    · simp [f,h']
    · simp [f,he j h₀ hn' h']
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    (mul_ne_zero (mul_ne_zero hi (sub_ne_zero.mpr hb)) (sub_ne_zero.mpr hc)) (ha.symm.trans hz)


theorem four_away (h : Hamilton x) (hi : ∃ i, x i ≠ 0) (e : Label) :
    ∃ a b c d, a ≠ e ∧ b ≠ e ∧ c ≠ e ∧
      x a ≠ 0 ∧ x b ≠ 0 ∧ x c ≠ 0 ∧ x d ≠ 0 ∧
      x a ≠ x b ∧ x a ≠ x c ∧ x b ≠ x c ∧ x a ≠ x d ∧ x b ≠ x d ∧ x c ≠ x d := by
  obtain ⟨i,hi⟩ := hi
  by_cases he : x e = 0
  · obtain ⟨j,hj,hji,_,_⟩ := separate_nonzero h hi hi hi
    obtain ⟨k,hk,hki,hkj,_⟩ := separate_nonzero h hi hji.symm hji.symm
    obtain ⟨l,hl,hli,hlj,hlk⟩ := separate_nonzero h hi hji.symm hki.symm
    exact ⟨i,j,k,l,fun hh => hi (hh ▸ he),fun hh => hj (hh ▸ he),fun hh => hk (hh ▸ he),
      hi,hj,hk,hl,hji.symm,hki.symm,hkj.symm,hli.symm,hlj.symm,hlk.symm⟩
  obtain ⟨j,hj,hje,_,_⟩ := separate_nonzero h he he he
  obtain ⟨k,hk,hke,hkj,_⟩ := separate_nonzero h he hje.symm hje.symm
  obtain ⟨l,hl,hle,hlj,hlk⟩ := separate_nonzero h he hje.symm hke.symm
  exact ⟨j,k,l,e,mt (congrArg x) hje,mt (congrArg x) hke,mt (congrArg x) hle,
    hj,hk,hl,he,hkj.symm,hlj.symm,hlk.symm,hje,hke,hle⟩

end Septic.Parameters
