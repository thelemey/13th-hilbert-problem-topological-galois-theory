import Septic.HasseValuation

/-! Записка 55. §2. Нули и полюса корня над бесконечностью. Частное x/t цело, а x имеет порядок, кратный шести, в каждом нуле. -/
namespace Septic.HasseWitt
open Finset Frobenius
open scoped Classical WithZero
variable {M : Type} [Field M] {t x : M} {v : Valuation M ℤᵐ⁰}
    (hx : f t t (t^6) x = 0)

omit hx in
theorem dominant_term (ht : 1 < v t) (hy : v x < v t) :
    v (partner t x) = v t ^ 6 := by
  have h₂ : v t * v x ^ 2 < v t ^ 6 := by
    calc
      _ ≤ v t * v t ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le' hy.le 2) zero_le'
      _ = v t ^ 3 := (pow_succ' _ 2).symm
      _ < _ := pow_lt_pow_right₀ ht (by decide)
  have h₁ : v t * v x < v t ^ 6 := by
    calc
      _ ≤ v t * v t := mul_le_mul_of_nonneg_left hy.le zero_le'
      _ = v t ^ 2 := (sq _).symm
      _ < _ := pow_lt_pow_right₀ ht (by decide)
  rw [← map_pow]
  apply v.map_eq_of_sub_lt
  rw [partner,add_sub_cancel_right,map_pow]
  apply v.map_add_lt
  · apply v.map_add_lt
    · rw [map_pow]
      exact pow_lt_pow_left₀ hy zero_le' (by decide)
    · rwa [map_mul,map_pow]
  · rwa [map_mul]

include hx

theorem at_infinity (ht : 1 < v t) :
    v x = v t ∨ (v x < 1 ∧ placeOrder v x = -6 * placeOrder v t) := by
  have hb : v x ≤ v t := by
    rcases le_or_gt (v x) 1 with hm|hm
    · exact hm.trans ht.le
    exact pole_bound hx hm
  rcases hb.eq_or_lt with he|he
  · exact Or.inl he
  right
  have hp := product_value hx v
  rw [dominant_term ht he] at hp
  have hv : v x = v (t⁻¹ ^ 6) := by
    rw [map_pow,v.map_inv,inv_pow]
    exact eq_inv_of_mul_eq_one_left hp
  have ho : placeOrder v x = -6 * placeOrder v t := by
    rw [show placeOrder v x = placeOrder v (t⁻¹^6) by rw [placeOrder,hv,placeOrder],
      p_order,inv_order]
    ring
  exact ⟨(order_pos v (root_ne_zero hx)).mp (by have := order_of_pole v ht;omega),ho⟩

theorem zero_lower (hy : v x < 1) : 6 ≤ placeOrder v x := by
  have ht := parameter_pole hx hy
  have hh := (at_infinity hx ht).resolve_left (hy.trans ht).ne
  have := order_of_pole v ht
  omega

theorem pole_equal (hy : 1 < v x) : 1 < v t ∧ placeOrder v x = placeOrder v t := by
  have ht := hy.trans_le (pole_bound hx hy)
  have hh := (at_infinity hx ht).resolve_right (fun h => hy.not_ge h.1.le)
  exact ⟨ht,by rw [placeOrder,hh,placeOrder]⟩

end Septic.HasseWitt
