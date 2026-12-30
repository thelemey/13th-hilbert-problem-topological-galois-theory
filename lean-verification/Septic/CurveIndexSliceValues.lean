import Septic.CurveIndexSlicePolynomial
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Записка 04. §4. Попарно различные ненулевые критические значения и кратность два. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}

variable [CharZero M]

theorem critical_exists [IsAlgClosed M] (hj : j = 1 ∨ j = 2) :
    ∃ x : M, Critical j x := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-(j:M)/7) (n:=7-j) (by omega)
  exact ⟨x,by rw [Critical,hx,mul_div_cancel₀ _ (by norm_num : (7:M) ≠ 0)]⟩

theorem Critical.ne (h : Critical j x) (hj : j = 1 ∨ j = 2) : x ≠ 0 := by
  rintro rfl
  rcases hj with rfl|rfl <;> norm_num [Critical] at h

theorem Critical.value_ne (h : Critical j x) (hj : j = 1 ∨ j = 2) : sliceValue j x ≠ 0 := by
  have he := h.value hj
  have hn : (7:M)-(j:M) ≠ 0 := by rcases hj with rfl|rfl <;> norm_num
  intro hz
  rw [hz,mul_zero] at he
  exact mul_ne_zero hn (pow_ne_zero _ (h.ne hj)) he.symm

theorem Critical.distinct (h : Critical j x) (hy : Critical j y) (hj : j = 1 ∨ j = 2)
    (he : sliceValue j x = sliceValue j y) : x = y := by
  have hn : (7:M)-(j:M) ≠ 0 := by rcases hj with rfl|rfl <;> norm_num
  have hh : x^j = y^j := by
    apply mul_left_cancel₀ hn
    rw [← h.value hj,← hy.value hj,he]
  rcases hj with rfl|rfl
  · simpa using hh
  have hu : x^5 = y^5 := mul_left_cancel₀ (by norm_num : (7:M) ≠ 0)
    ((show 7*x^5 = -(2:M) from by simpa [Critical] using h).trans
      (show 7*y^5 = -(2:M) from by simpa [Critical] using hy).symm)
  rw [show (5:ℕ) = 2*2+1 from rfl,pow_succ,pow_succ y,pow_mul,pow_mul,hh] at hu
  exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (hy.ne (.inr rfl)))) hu

theorem Critical.second (h : Critical j x) (hj : j = 1 ∨ j = 2) (s : M) :
    (slicePoly j s).derivative.derivative.eval x ≠ 0 := by
  have hn := h.ne hj
  intro he
  rcases hj with rfl|rfl <;> norm_num [Critical,slicePoly,derivative_pow,derivative_mul] at h he
  · exact hn he
  · have hh : (10:M) = 0 := by linear_combination 6*h - he
    norm_num at hh

end Septic.CurveIndex
