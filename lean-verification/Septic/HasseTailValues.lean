import Septic.HasseTail
import Septic.FrobeniusMatrixCriterion

/-! Записка 55. §3. Явное вычисление второй свёртки на последних четырёх единичных векторах. -/
namespace Septic.HasseWitt
open Finset Matrix Frobenius
open scoped Classical
variable {M N : Type} [Field M] [Field N] {four : Bool}
    {W : Label → Label → M} {i j : Label}

open Equiv

theorem tail_switch (M : Type) [Field M] {a b : Label} (ha : a < 3) (hb : b < 3)
    (hab : a ≠ b) (i j : Label) :
    tailMinor M i j = -tailMinor M (swap a b i) (swap a b j) := by
  have hh (l : Fin 4) : swap a b (tailIndex l) = tailIndex l := by
    have h : (3:Label) ≤ tailIndex l := by fin_cases l <;> decide
    exact swap_apply_of_ne_of_ne (ha.trans_le h).ne' (hb.trans_le h).ne'
  rw [tail_permute M (swap a b) hh i j,Perm.sign_swap hab]
  simp

theorem tail_six (M : Type) [Field M] :
    tailMinor M 0 1 = 1 ∧ tailMinor M 1 2 = 1 ∧ tailMinor M 2 0 = 1 ∧
    tailMinor M 1 0 = -1 ∧ tailMinor M 2 1 = -1 ∧ tailMinor M 0 2 = -1 := by
  have h10 : tailMinor M 1 0 = -1 := by
    rw [tail_switch M (by decide : (0:Label) < 3) (by decide : (2:Label) < 3) (by decide),
      swap_apply_left,show swap (0:Label) 2 1 = 1 by decide,tail_one]
  have h02 : tailMinor M 0 2 = -1 := by
    rw [tail_switch M (by decide : (0:Label) < 3) (by decide : (1:Label) < 3) (by decide),
      swap_apply_left,show swap (0:Label) 1 2 = 2 by decide,tail_one]
  refine ⟨?_,tail_one M,?_,h10,?_,h02⟩
  · rw [tail_switch M (by decide : (0:Label) < 3) (by decide : (1:Label) < 3) (by decide),
      swap_apply_left,swap_apply_right,h10,neg_neg]
  · rw [tail_switch M (by decide : (0:Label) < 3) (by decide : (2:Label) < 3) (by decide),
      swap_apply_left,swap_apply_right,h02,neg_neg]
  rw [tail_switch M (by decide : (1:Label) < 3) (by decide : (2:Label) < 3) (by decide),
    swap_apply_left,swap_apply_right,tail_one]

theorem tail_small (i : Label) (hi : i ∉ ({0,1,2}:Finset Label)) :
    ∃ a : Fin 4, i = tailIndex a := by
  revert hi
  fin_cases i <;> decide

theorem triangle_value (hw : Frobenius.Balanced W) :
    contraction W true (tailRows M) = 2 * (W 0 1 + W 1 2 + W 2 0) := by
  let S : Finset Label := {0,1,2}
  let f (i j : Label) := W i j * tailMinor M i j
  have he : contraction W true (tailRows M) = ∑ i ∈ S, ∑ j ∈ S, f i j := by
    rw [contraction_apply]
    change (∑ i, ∑ j, f i j) = _
    rw [← sum_subset (subset_univ S) (f:=fun i => ∑ j, f i j) (by
      intro i _ hi
      obtain ⟨a,rfl⟩ := tail_small i hi
      exact sum_eq_zero fun j _ => by simp only [f,(tail_repeated M a j).1,mul_zero])]
    apply sum_congr rfl
    intro i _
    symm
    apply sum_subset (subset_univ S)
    intro j _ hj
    obtain ⟨a,rfl⟩ := tail_small j hj
    simp only [f,(tail_repeated M a i).2,mul_zero]
  obtain ⟨h01,h12,h20,h10,h21,h02⟩ := tail_six M
  rw [he]
  simp only [S,sum_insert (by decide : (0:Label) ∉ ({1,2}:Finset Label)),
    sum_insert (by decide : (1:Label) ∉ ({2}:Finset Label)),sum_singleton,f,tail_diag,
    h01,h12,h20,h10,h21,h02,hw.skew 0 1,hw.skew 1 2,hw.skew 2 0]
  ring

end Septic.HasseWitt
