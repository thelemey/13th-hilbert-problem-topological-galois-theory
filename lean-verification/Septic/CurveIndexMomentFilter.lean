import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card

/-! Записка 04. §7. Отделение значений посредством последовательных разностей моментов. -/
namespace Septic.CurveIndex
open Finset Equiv
open scoped Classical
variable {k : Type} [Field k] {m n : ℕ} {x : Fin n → k}

noncomputable def nonzeroValues (x : Fin n → k) : Finset k := (univ.image x).erase 0

theorem mem_nonzero_values {a : k} : a ∈ nonzeroValues x ↔ a ≠ 0 ∧ ∃ i, x i = a := by
  simp [nonzeroValues]

theorem filtered_moment (hx : ∀ j : Fin m, ∑ i, x i ^ (j.val+1) = 0)
    (T : Finset k) (s : ℕ) (hs : s + T.card < m) :
    ∑ i, x i ^ (s+1) * ∏ a ∈ T, (x i - a) = 0 := by
  induction T using Finset.induction_on generalizing s with
  | empty =>
    simp only [prod_empty,mul_one]
    exact hx ⟨s,by omega⟩
  | @insert b T hb ih =>
    rw [card_insert_of_notMem hb] at hs
    have he (i) :
        x i ^ (s+1) * ∏ a ∈ insert b T, (x i - a) =
        x i ^ (s+1+1) * ∏ a ∈ T, (x i - a) - b * (x i ^ (s+1) * ∏ a ∈ T, (x i - a)) := by
      rw [prod_insert hb,pow_succ (x i) (s+1),← mul_assoc,mul_sub,sub_mul,mul_comm _ b,
        mul_assoc b]
    rw [sum_congr rfl (fun i _ => he i),sum_sub_distrib,← mul_sum,
      ih (s+1) (by omega),ih s (by omega),mul_zero,sub_zero]

end Septic.CurveIndex
