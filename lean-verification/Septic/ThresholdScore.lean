import Septic.ThresholdFanoMarks
import Septic.ThresholdTypes

/-! Записка 53. Одна линейная комбинация двух подсчётов, одинаковая для всех орбит. -/
namespace Septic.Threshold
open Finset MulAction Equiv Equiv.Perm
open scoped Classical

open Fano

noncomputable def score (g : A7) : ℤ := 50 * mark Label g + mark Planes g

noncomputable def weight (I : Subgroup A7) : ℤ := ∑ g ∈ moves I, score g

theorem weight_eq (I : Subgroup A7) : weight I = 50 * cost Label I + cost Planes I := by
  simp only [weight,score,cost,sum_add_distrib,mul_sum]

theorem weight_nonneg (I : Subgroup A7) : 0 ≤ weight I := by
  rw [weight_eq]
  exact add_nonneg (mul_nonneg (by decide) (cost_nonneg _ _)) (cost_nonneg _ _)

variable {g : A7}

theorem score_label (g : A7) : 50 * (7 - (g.val.support.card : ℤ)) ≤ score g := by
  rw [score,mark_label]
  exact le_add_of_nonneg_right (Int.natCast_nonneg _)

theorem score_two (ho : orderOf g = 2) : 156 ≤ score g := by
  have hc : g.val.support.card = 4 := by
    have hh := shape g
    unfold Shape at hh
    omega
  have ht := twice (by decide : Nat.Prime 2) ((Subgroup.orderOf_coe g).trans ho) hc
  have hm := six g (.inl ht)
  rw [score,mark_label,hc]
  omega

theorem score_three (ho : orderOf g = 3) : 56 ≤ score g := by
  by_cases hc : g.val.support.card = 6
  · have ht := twice (by decide : Nat.Prime 3) ((Subgroup.orderOf_coe g).trans ho) hc
    have hm := six g (.inr ht)
    rw [score,mark_label,hc]
    omega
  have hh := shape g
  unfold Shape at hh
  have he := score_label g
  omega

theorem score_four (ho : orderOf g = 4) : 50 ≤ score g := by
  have hh := shape g
  unfold Shape at hh
  have he := score_label g
  omega

theorem score_five (ho : orderOf g = 5) : 100 ≤ score g := by
  have hh := shape g
  unfold Shape at hh
  have he := score_label g
  omega

end Septic.Threshold
