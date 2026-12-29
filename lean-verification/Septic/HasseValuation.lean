import Septic.FrobeniusDivisorDegree
import Septic.RootLabels

/-! Записка 55. §2. При полюсе корня параметр имеет полюс не меньшего порядка. В нуле корня параметр обязательно имеет полюс. -/
namespace Septic.HasseWitt
open Finset Frobenius
open scoped Classical WithZero
variable {M : Type} [Field M] {t x : M} {v : Valuation M ℤᵐ⁰}
    (hx : f t t (t^6) x = 0)

def partner (t x : M) := x^6 + t*x^2 + t*x + t^6

include hx

theorem product : x * partner t x = -1 := by
  unfold partner
  unfold f at hx
  linear_combination hx

theorem product_value (v : Valuation M ℤᵐ⁰) : v x * v (partner t x) = 1 := by
  rw [← map_mul,product hx,v.map_neg,map_one]

theorem parameter_pole (hy : v x < 1) : 1 < v t := by
  by_contra! ht
  have hh : v (partner t x) ≤ 1 := by
    let a : v.valuationSubring := ⟨x,hy.le⟩
    let b : v.valuationSubring := ⟨t,ht⟩
    exact (a^6+b*a^2+b*a+b^6).property
  have hl : v x * v (partner t x) < 1 := (mul_le_of_le_one_right zero_le' hh).trans_lt hy
  rw [product_value hx] at hl
  exact lt_irrefl _ hl

omit hx in
theorem large_partner (hy : 1 < v x) (ht : v t < v x) : v (partner t x) = v x ^ 6 := by
  have h₂ : v t * v x ^ 2 < v x ^ 6 := by
    calc
      _ ≤ v x * v x ^ 2 := mul_le_mul_of_nonneg_right ht.le zero_le'
      _ = v x ^ 3 := (pow_succ' _ 2).symm
      _ < _ := pow_lt_pow_right₀ hy (by decide)
  have h₁ : v t * v x < v x ^ 6 := by
    calc
      _ ≤ v x * v x := mul_le_mul_of_nonneg_right ht.le zero_le'
      _ = v x ^ 2 := (sq _).symm
      _ < _ := pow_lt_pow_right₀ hy (by decide)
  rw [← map_pow]
  apply v.map_eq_of_sub_lt
  rw [partner,show x^6 + t*x^2 + t*x + t^6 - x^6 = t*x^2 + t*x + t^6 by ring,map_pow]
  apply v.map_add_lt
  · apply v.map_add_lt
    · rwa [map_mul,map_pow]
    · rwa [map_mul]
  · rw [map_pow]
    exact pow_lt_pow_left₀ ht zero_le' (by decide)

theorem pole_bound (hy : 1 < v x) : v x ≤ v t := by
  by_contra! ht
  have he := product_value hx v
  rw [large_partner hy ht,← pow_succ'] at he
  exact (one_lt_pow₀ hy (by decide : (7:ℕ) ≠ 0)).ne he.symm

theorem finite_root (ht : v t ≤ 1) : v x ≤ 1 :=
  le_of_not_gt fun hy => hy.not_ge ((pole_bound hx hy).trans ht)

end Septic.HasseWitt
