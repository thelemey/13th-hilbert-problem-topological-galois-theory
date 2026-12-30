import Septic.QuarticMotionCycleRows
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Записка 62. §6. Коэффициент третьей степени для каждого разбиения. -/
namespace Septic.QuarticMotion
open Polynomial

noncomputable def cycleProduct (m : CycleRow) : ℤ[X] :=
  let (a,b,c,d,e,f,g) := m
  (1-(-X)^1)^a *
    (1-(-X)^2)^b *
    (1-(-X)^3)^c *
    (1-(-X)^4)^d *
    (1-(-X)^5)^e *
    (1-(-X)^6)^f *
    (1-(-X)^7)^g

def thirdValue (m : CycleRow) : ℤ :=
  let (a,b,c,_,_,_,_) := m
  ((a:ℤ)-1)*((a:ℤ)-2)*((a:ℤ)-3)/6 - ((a:ℤ)-1)*b + c

set_option maxHeartbeats 5000000 in
theorem third_coefficient (m : CycleRow) (hm : totalSize m = 7) :
    ∃ Q : ℤ[X], cycleProduct m = (1+X)*Q ∧ Q.coeff 3 = thirdValue m := by
  have hh := (cycle_rows_iff m).mpr hm
  simp only [cycleRows,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨C (1 : ℤ)*X^0 + C (6 : ℤ)*X^1 + C (15 : ℤ)*X^2 + C (20 : ℤ)*X^3 + C (15 : ℤ)*X^4 + C (6 : ℤ)*X^5 + C (1 : ℤ)*X^6,?_,?_⟩
    · norm_num [cycleProduct]
      ring
    simp only [coeff_add,coeff_C_mul_X_pow]
    norm_num [thirdValue]
  · refine ⟨C (1 : ℤ)*X^0 + C (4 : ℤ)*X^1 + C (5 : ℤ)*X^2 + C (-5 : ℤ)*X^4 + C (-4 : ℤ)*X^5 + C (-1 : ℤ)*X^6,?_,?_⟩
    · norm_num [cycleProduct]
      ring
    simp only [coeff_add,coeff_C_mul_X_pow]
    norm_num [thirdValue]
  · refine ⟨C (1 : ℤ)*X^0 + C (2 : ℤ)*X^1 + C (-1 : ℤ)*X^2 + C (-4 : ℤ)*X^3 + C (-1 : ℤ)*X^4 + C (2 : ℤ)*X^5 + C (1 : ℤ)*X^6,?_,?_⟩
    · norm_num [cycleProduct]
      ring
    simp only [coeff_add,coeff_C_mul_X_pow]
    norm_num [thirdValue]
  · refine ⟨C (1 : ℤ)*X^0 + C (-3 : ℤ)*X^2 + C (3 : ℤ)*X^4 + C (-1 : ℤ)*X^6,?_,?_⟩
    · norm_num [cycleProduct]
      ring
    simp only [coeff_add,coeff_C_mul_X_pow]
    norm_num [thirdValue]
  · refine ⟨C (1 : ℤ)*X^0 + C (3 : ℤ)*X^1 + C (3 : ℤ)*X^2 + C (2 : ℤ)*X^3 + C (3 : ℤ)*X^4 + C (3 : ℤ)*X^5 + C (1 : ℤ)*X^6,?_,?_⟩
    · norm_num [cycleProduct]
      ring
    simp only [coeff_add,coeff_C_mul_X_pow]
    norm_num [thirdValue]
  · refine ⟨C (1 : ℤ)*X^0 + C (1 : ℤ)*X^1 + C (-1 : ℤ)*X^2 + C (1 : ℤ)*X^4 + C (-1 : ℤ)*X^5 + C (-1 : ℤ)*X^6,?_,?_⟩
    · norm_num [cycleProduct]
      ring
    simp only [coeff_add,coeff_C_mul_X_pow]
    norm_num [thirdValue]
  · refine ⟨C (1 : ℤ)*X^0 + C (-1 : ℤ)*X^1 + C (-1 : ℤ)*X^2 + C (2 : ℤ)*X^3 + C (-1 : ℤ)*X^4 + C (-1 : ℤ)*X^5 + C (1 : ℤ)*X^6,?_,?_⟩
    · norm_num [cycleProduct]
      ring
    simp only [coeff_add,coeff_C_mul_X_pow]
    norm_num [thirdValue]
  · refine ⟨C (1 : ℤ)*X^0 + C (2 : ℤ)*X^3 + C (1 : ℤ)*X^6,?_,?_⟩
    · norm_num [cycleProduct]
      ring
    simp only [coeff_add,coeff_C_mul_X_pow]
    norm_num [thirdValue]
  · refine ⟨C (1 : ℤ)*X^0 + C (2 : ℤ)*X^1 + C (1 : ℤ)*X^2 + C (-1 : ℤ)*X^4 + C (-2 : ℤ)*X^5 + C (-1 : ℤ)*X^6,?_,?_⟩
    · norm_num [cycleProduct]
      ring
    simp only [coeff_add,coeff_C_mul_X_pow]
    norm_num [thirdValue]
  · refine ⟨C (1 : ℤ)*X^0 + C (-1 : ℤ)*X^2 + C (-1 : ℤ)*X^4 + C (1 : ℤ)*X^6,?_,?_⟩
    · norm_num [cycleProduct]
      ring
    simp only [coeff_add,coeff_C_mul_X_pow]
    norm_num [thirdValue]
  · refine ⟨C (1 : ℤ)*X^0 + C (-1 : ℤ)*X^1 + C (1 : ℤ)*X^2 + C (-1 : ℤ)*X^4 + C (1 : ℤ)*X^5 + C (-1 : ℤ)*X^6,?_,?_⟩
    · norm_num [cycleProduct]
      ring
    simp only [coeff_add,coeff_C_mul_X_pow]
    norm_num [thirdValue]
  · refine ⟨C (1 : ℤ)*X^0 + C (1 : ℤ)*X^1 + C (1 : ℤ)*X^5 + C (1 : ℤ)*X^6,?_,?_⟩
    · norm_num [cycleProduct]
      ring
    simp only [coeff_add,coeff_C_mul_X_pow]
    norm_num [thirdValue]
  · refine ⟨C (1 : ℤ)*X^0 + C (-1 : ℤ)*X^1 + C (1 : ℤ)*X^5 + C (-1 : ℤ)*X^6,?_,?_⟩
    · norm_num [cycleProduct]
      ring
    simp only [coeff_add,coeff_C_mul_X_pow]
    norm_num [thirdValue]
  · refine ⟨C (1 : ℤ)*X^0 + C (-1 : ℤ)*X^6,?_,?_⟩
    · norm_num [cycleProduct]
      ring
    simp only [coeff_add,coeff_C_mul_X_pow]
    norm_num [thirdValue]
  · refine ⟨C (1 : ℤ)*X^0 + C (-1 : ℤ)*X^1 + C (1 : ℤ)*X^2 + C (-1 : ℤ)*X^3 + C (1 : ℤ)*X^4 + C (-1 : ℤ)*X^5 + C (1 : ℤ)*X^6,?_,?_⟩
    · norm_num [cycleProduct]
      ring
    simp only [coeff_add,coeff_C_mul_X_pow]
    norm_num [thirdValue]

end Septic.QuarticMotion
