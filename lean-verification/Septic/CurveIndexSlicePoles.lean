import Septic.CurveIndexSlicePolynomial
import Septic.NinetyPole

/-! Записка 04. §4. Полюса на прямой u = 1 и степень отображения одной метки. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}

theorem slice_pole (hj : j < 7) (hx : 1 < v x) :
    v (sliceValue j x) = v (x^7) := by
  rw [sliceValue,v.map_add_eq_of_lt_left]
  rw [map_pow,map_pow]
  exact pow_lt_pow_right₀ hx hj

theorem slice_pole_order (hj : j < 7) (v : Valuation M ℤᵐ⁰) (x : M) :
    poleOrder v (sliceValue j x) = 7*poleOrder v x := by
  unfold poleOrder
  rcases le_or_gt (v x) 1 with hx|hx
  · have hh : v (sliceValue j x) ≤ 1 := by
      unfold sliceValue
      apply v.map_add_le <;> rw [map_pow] <;> exact pow_le_one₀ zero_le' hx
    have hu := order_nonneg _ hx
    have he := order_nonneg _ hh
    omega
  have hu : placeOrder v (sliceValue j x) = placeOrder v (x^7) := by
    unfold placeOrder
    rw [slice_pole hj hx]
  rw [hu,order_power]
  omega

theorem slice_member (k : Type) [Field k] [Algebra k M] (j : ℕ) (x : M) :
    sliceValue j x ∈ k⟮x⟯ := by
  have hh := mem_adjoin_simple_self k x
  exact k⟮x⟯.add_mem (k⟮x⟯.toSubalgebra.pow_mem hh 7) (k⟮x⟯.toSubalgebra.pow_mem hh j)

theorem slice_trans (hs : Transcendental k s) (he : sliceValue j x = s) :
    Transcendental k x := by
  intro ha
  haveI : Algebra.IsAlgebraic k k⟮x⟯ := isAlgebraic_adjoin_simple ha.isIntegral
  let z : k⟮x⟯ := ⟨s,he ▸ slice_member k j x⟩
  exact hs ((Algebra.IsAlgebraic.isAlgebraic (R:=k) z).algHom k⟮x⟯.val)

theorem slice_ratio [CharZero M] [IsAlgClosed k] (hj : j < 7)
    (h : CurveField k M) (hs : Transcendental k s) (he : sliceValue j x = s) :
    finrank k⟮s⟯ M = 7 * finrank k⟮x⟯ M := by
  have hx := slice_trans hs he
  obtain ⟨S,hS,hc⟩ := h.support {x,s}
  rw [← h.degree hS (hc s (by simp)) hs,← h.degree hS (hc x (by simp)) hx]
  unfold mapDegree
  rw [mul_sum]
  exact sum_congr rfl fun v _ => he ▸ slice_pole_order hj v x

end Septic.CurveIndex
