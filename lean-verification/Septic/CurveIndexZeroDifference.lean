import Septic.PriceMoveZero

/-! Записка 04. §4. Разность кратностей нулей сечений как порядок квадрата их отношения. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}

theorem zeros_order (hz : z ≠ 0) (hs : z ∈ divisorSpace k f) :
    (zeros f z w : ℤ) = placeOrder w.val z + f w.val :=
  Int.toNat_of_nonneg ((mem_series hz).mp hs _)

theorem order_two (hz : z ≠ 0) (hs : z ∈ divisorSpace k f)
    (ha : a ≠ 0) (ht : a ∈ divisorSpace k f)
    (h₁ : zeros f z w = 1) (h₀ : zeros f a w = 0) :
    placeOrder w.val (z^2 / a^2) = 2 := by
  have he := zeros_order (w:=w) hz hs
  have hf := zeros_order (w:=w) ha ht
  rw [order_div _ (pow_ne_zero _ hz) (pow_ne_zero _ ha),order_square _ hz,order_square _ ha]
  omega

theorem zeros_square {b : D} (h : a^2 = b^2) :
    zeros f a w = zeros f b w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hh|hh
  · rw [hh]
  rw [hh,zeros,zeros,placeOrder,placeOrder,Valuation.map_neg]

theorem same_coset (hs : ∀ h ∈ H, τ h (z^2) = z^2) (g : G) (h : G) (hh : h ∈ H) :
    zeros f (τ (g*h) z) w = zeros f (τ g z) w := by
  apply zeros_square
  rw [← map_pow,← map_pow,map_mul,AlgEquiv.mul_apply,hs h hh]

theorem ratio_fixed (hs : ∀ h ∈ H, τ h (z^2) = z^2) {s g : G}
    (ht : s ∈ H) (hg : g⁻¹ * s * g ∈ H) :
    τ s (z^2 / (τ g z)^2) = z^2 / (τ g z)^2 := by
  have he : τ s (τ g (z^2)) = τ g (z^2) := by
    have hh := congrArg (τ g) (hs _ hg)
    rwa [← AlgEquiv.mul_apply,← map_mul,← mul_assoc,mul_inv_cancel_left,
      map_mul,AlgEquiv.mul_apply] at hh
  rw [← map_pow,map_div₀,hs _ ht,he]

end Septic.CurveIndex
