import Septic.CurveIndexSliceTransitive
import Septic.CurveIndexSliceDouble

/-! Записка 04. §4. Отделимость многочлена на общей точке прямой. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}

variable [CharZero M]

theorem Critical.algebraic (h : Critical j x) (hj : j = 1 ∨ j = 2)
    (k : Type) [Field k] [Algebra k M] : IsAlgebraic k x := by
  apply IsAlgebraic.of_pow (n:=7-j) (by omega)
  have he : x^(7-j) = algebraMap k M (-(j:k)/7) := by
    rw [map_div₀,map_neg,map_natCast,map_ofNat,eq_div_iff (by norm_num : (7:M) ≠ 0),mul_comm]
    exact h
  rw [he]
  exact isAlgebraic_algebraMap _

theorem slice_simple (hj : j = 1 ∨ j = 2) (ht : Transcendental k s)
    (he : sliceValue j x = s) : (slicePoly j s).derivative.eval x ≠ 0 := by
  intro hd
  apply slice_trans ht he
  rcases (slice_critical hj).mp hd with ⟨rfl,_⟩ | hc
  · exact isAlgebraic_zero
  exact hc.algebraic hj k

theorem slice_separable [IsAlgClosed M] (hj : j = 1 ∨ j = 2) (ht : Transcendental k s) :
    (slicePoly j s).Separable := by
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed M M _ _).mpr
  intro t
  apply or_iff_not_imp_left.mpr
  intro h
  exact slice_simple hj ht (slice_root.mp (not_not.mp h))

end Septic.CurveIndex
