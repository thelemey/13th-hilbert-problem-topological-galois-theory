import Septic.HasseCechLaurent

/-! Записка 55. §4. Рациональные функции, регулярные над пересечением двух карт, в точности многочлены Лорана. -/
namespace Septic.HasseWitt
open Finset Polynomial Pic Ninety IntermediateField
open scoped Classical WithZero IntermediateField LaurentPolynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {w : Place k M} {d : ℕ} (ht : Transcendental k t)

namespace Cech

open LaurentPolynomial

def Overlap (k : Type) [Field k] [Algebra k M] (t x : M) :=
  x ∈ k⟮t⟯ ∧ ∀ w : Place k M, w.val t = 1 → w.val x ≤ 1

variable [CharP M 17] [IsAlgClosed k] (h : CurveField k M)

include h ht

theorem clear_zero (hx : Overlap k t x) :
    ∃ (n : ℕ) (P : k[X]), aeval t P = t^n * x := by
  by_cases hn : x = 0
  · exact ⟨0,0,by simp [hn]⟩
  obtain ⟨A,B,he⟩ := (mem_adjoin_simple_iff k x).mp hx.1
  have hne := div_ne_zero_iff.mp (he.symm ▸ hn : aeval t A / aeval t B ≠ 0)
  have hb : B ≠ 0 := fun h₀ => hne.2 (by rw [h₀,map_zero])
  let n := B.rootMultiplicity 0
  have ht' := parameter_ne ht
  refine ⟨n,regular_rational h ht (mul_mem (pow_mem (mem_adjoin_simple_self k t) n) hx.1) ?_⟩
  intro w a hv
  have hu := finite_value hv
  rcases hu.eq_or_lt with hu|hu
  · exact order_nonneg _ (val_mul_bound (by rw [map_pow,hu,one_pow]) (hx.2 w hu))
  have hz : Value w t 0 := by rwa [value_iff,map_zero,sub_zero]
  have hvb := eval_order hz (by rwa [map_zero,sub_zero]) B hb
  rw [map_zero,sub_zero] at hvb
  rw [order_mul _ (pow_ne_zero _ ht') hn,order_power,he,order_div _ hne.1 hne.2,hvb]
  have ha := order_nonneg _ (finite_value (poly_value hv A))
  unfold n
  omega

theorem overlap_expansion (hx : Overlap k t x) :
    ∃ p : k[T;T⁻¹], realize ht p = x := by
  obtain ⟨n,P,hP⟩ := clear_zero ht h hx
  refine ⟨toLaurent P * T (-(n:ℤ)),?_⟩
  rw [map_mul,realize_poly,realize_T,hP,zpow_neg,zpow_natCast,
    mul_comm (t^n),mul_inv_cancel_right₀ (pow_ne_zero _ (parameter_ne ht))]


end Cech

end Septic.HasseWitt
