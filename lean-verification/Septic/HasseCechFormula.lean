import Septic.HasseCechShift

/-! Записка 55. §5. Формула (5) на произвольной коцепи. Инвариантность границ и точное действие на координатах. -/
namespace Septic.HasseWitt
open Finset Polynomial Pic Ninety IntermediateField
open scoped Classical WithZero IntermediateField LaurentPolynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {w : Place k M} {d : ℕ} (ht : Transcendental k t)

namespace Cech
open LaurentPolynomial
variable {four : Bool}

variable [CharP k 17] {D l : ℕ} {P : k[X]}
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem shift_polynomial (hd : (P*X^d).natDegree ≤ 17 * D) (hl : l ∈ Ico 1 d)
    (p : k[T;T⁻¹]) :
    (toLaurent P * p^17 : k[T;T⁻¹]) (-(l:ℤ)) =
    ∑ j : ↥(Ico 1 D), (if l ≤ 17*j.val then P.coeff (17*j.val-l) else 0) *
      p (-(j.val:ℤ)) ^ 17 := by
  induction p using LaurentPolynomial.induction_on' with
  | C_mul_T m a => exact shift_sum hd hl a m
  | add p q hp hq =>
    letI := charP_of_injective_algebraMap' k k[T;T⁻¹] 17
    have hadd (u v : k[T;T⁻¹]) (n : ℤ) : (u + v : k[T;T⁻¹]) n = u n + v n := rfl
    rw [add_pow_char _ _ 17,mul_add]
    simp only [hadd,hp,hq,add_pow_char _ _ 17,mul_add,sum_add_distrib]

noncomputable def rise (p : Chains k four) : Chains k four := fun J =>
  ∑ I, toLaurent (wedgeMatrix (X:k[X]) J I).det * (p I)^17

theorem read_rise (p : Chains k four) :
    read k four (rise p) = (HW k four).mulVec (fun i => (read k four p i)^17) := by
  funext j
  rw [read_apply,rise,Matrix.mulVec,dotProduct,Fintype.sum_sigma]
  rw [Finsupp.finset_sum_apply]
  apply sum_congr rfl
  intro I _
  exact shift_polynomial (InfinityChart.weighted_minor j.1 I).1 j.2.property (p I)

theorem boundary_rise (p : Chains k four) (h : Boundary p) : Boundary (rise p) := by
  rw [← read_zero] at h ⊢
  rw [read_rise,h]
  simp
  exact Matrix.mulVec_zero _


end Cech

end Septic.HasseWitt
