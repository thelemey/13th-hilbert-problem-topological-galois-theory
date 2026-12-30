import Septic.CurveIndexLinearNormalize
import Mathlib.Algebra.BigOperators.Field

/-! Записка 04. §7, лемма 4. Эквивалентность систем уравнений до и после нормировки. -/
namespace Septic.CurveIndex
open Finset IntermediateField
open scoped Classical
variable {k M I : Type} [Field k] [Field M] [Algebra k M] [Fintype I] {d : ℕ}
    {A : Fin (d+1) × Option I → M} {x : I → M}

def affineSlice (A : Fin (d+1) × Option I → M) (x : I → M) : Prop :=
  ∀ i, A (i,none) + ∑ j, A (i,some j)*x j = 0

def projectiveSlice (B : Fin (d+1) × I → M) (x : I → M) : Prop :=
  ∀ i, (∑ j, B (i,j)*x j) = if i = 0 then 1 else 0

theorem normal_entry_sum (h : A (0,none) ≠ 0) :
    (∑ j, normalEntry A j*x j) = 1 ↔ A (0,none) + ∑ j, A (0,some j)*x j = 0 := by
  simp only [normalEntry,div_mul_eq_mul_div,neg_mul,← sum_div,sum_neg_distrib]
  rw [div_eq_iff h,one_mul,eq_comm,eq_neg_iff_add_eq_zero]

theorem normal_rows_slice (h : A (0,none) ≠ 0) :
    affineSlice A x ↔ projectiveSlice (normalRows A) x := by
  constructor
  · intro hx i
    have h₀ := (normal_entry_sum h).mpr (hx 0)
    by_cases hi : i = 0
    · subst i;simpa only [normalRows,if_true] using h₀
    simp only [normalRows,if_neg hi,add_mul,mul_assoc,sum_add_distrib,← mul_sum,h₀,mul_one]
    rw [add_comm]
    exact hx i
  intro hx i
  have h₀ : (∑ j, normalEntry A j*x j) = 1 := by
    simpa only [normalRows,if_true] using hx 0
  by_cases hi : i = 0
  · subst i;exact (normal_entry_sum h).mp h₀
  have hh := hx i
  simp only [normalRows,if_neg hi,add_mul,mul_assoc,sum_add_distrib,← mul_sum,h₀,mul_one] at hh
  rwa [add_comm]

end Septic.CurveIndex
