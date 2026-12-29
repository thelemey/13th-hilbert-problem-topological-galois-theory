import Septic.HasseCechCoefficients
import Septic.HasseCechOverlap

/-! Записка 55. §4. Регулярность над двумя картами в точности задаёт две границы носителя. -/
namespace Septic.HasseWitt
open Finset Polynomial Pic Ninety IntermediateField
open scoped Classical WithZero IntermediateField LaurentPolynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {w : Place k M} {d : ℕ} (ht : Transcendental k t)

namespace Cech

open LaurentPolynomial

def Lower (p : k[T;T⁻¹]) := ∀ n : ℤ, n < 0 → p n = 0

def Upper (d : ℕ) (p : k[T;T⁻¹]) := ∀ n : ℤ, -(d:ℤ) < n → p n = 0

theorem on_overlap (p : k[T;T⁻¹]) : Overlap k t (realize ht p) := by
  refine ⟨realize_mem ht p,fun w hw => ?_⟩
  rw [realize_sum]
  apply w.val.map_sum_le
  intro n _
  apply val_mul_bound (w.property.2 _)
  rw [map_zpow₀,hw,one_zpow]

theorem lower_regular {p : k[T;T⁻¹]} (hp : Lower p) (hw : w.val t ≤ 1) :
    w.val (realize ht p) ≤ 1 := by
  rw [realize_sum]
  apply w.val.map_sum_le
  intro n hn
  apply val_mul_bound (w.property.2 _)
  have he : 0 ≤ n := le_of_not_gt (fun h => Finsupp.mem_support_iff.mp hn (hp _ h))
  lift n to ℕ using he
  rw [zpow_natCast,map_pow]
  exact pow_le_one₀ zero_le' hw

theorem upper_regular {p : k[T;T⁻¹]} (hp : Upper d p) (hw : 1 ≤ w.val t) :
    w.val (t^d * realize ht p) ≤ 1 := by
  rw [realize_sum,mul_sum]
  apply w.val.map_sum_le
  intro n hn
  rw [mul_left_comm,← zpow_natCast,← zpow_add₀ (parameter_ne ht)]
  apply val_mul_bound (w.property.2 _)
  have he : n ≤ -(d:ℤ) := le_of_not_gt (fun h => Finsupp.mem_support_iff.mp hn (hp _ h))
  rw [map_zpow₀]
  exact zpow_le_one_of_nonpos₀ hw (by omega)

variable [CharP M 17] [IsAlgClosed k] (h : CurveField k M)

include h

theorem lower_iff (p : k[T;T⁻¹]) :
    Lower p ↔ ∀ w : Place k M, w.val t ≤ 1 → w.val (realize ht p) ≤ 1 := by
  refine ⟨fun hp _ hw => lower_regular ht hp hw,fun hh => ?_⟩
  obtain ⟨P,hP⟩ := regular_rational h ht (realize_mem ht p)
    (fun w _ hw => order_nonneg _ (hh w (finite_value hw)))
  have he := realize_injective ht ((realize_poly ht P).trans hP)
  rw [← he]
  intro n hn
  rw [polynomial_coeff,if_neg (not_le.mpr hn)]

theorem upper_iff (p : k[T;T⁻¹]) (d : ℕ) :
    Upper d p ↔ ∀ w : Place k M, 1 ≤ w.val t → w.val (t^d * realize ht p) ≤ 1 := by
  refine ⟨fun hp _ hw => upper_regular ht hp hw,fun hh => ?_⟩
  have hr : t^d * realize ht p ∈ k⟮t⁻¹⟯ := by
    rw [inverse_parameter]
    exact mul_mem (pow_mem (mem_adjoin_simple_self k t) _) (realize_mem ht p)
  obtain ⟨P,hP⟩ := regular_rational h (inverse_transcendental ht) hr (by
    intro w _ hw
    apply order_nonneg
    apply hh
    have hu := finite_value hw
    rw [map_inv₀,inv_le_one₀ (lt_of_le_of_ne zero_le' (val_ne_zero _ (parameter_ne ht)).symm)] at hu
    exact hu)
  have he : invert (toLaurent P) = p * T (d:ℤ) := by
    apply realize_injective ht
    rw [realize_inverse,hP,map_mul,realize_T,zpow_natCast,mul_comm]
  intro n hn
  have hc := congrArg (fun q : k[T;T⁻¹] => q (n+d)) he
  dsimp only at hc
  rw [shift_coeff,add_sub_cancel_right,invert_apply,polynomial_coeff,if_neg (by omega)] at hc
  exact hc.symm


end Cech

end Septic.HasseWitt
