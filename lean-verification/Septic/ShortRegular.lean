import Septic.ShortUnit

/-! Записка 50. Регулярность dx/y для произвольного гладкого короткого уравнения. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}
variable {A B : F}
open InvariantForm

theorem val_short_pole (hv : CurvePlace F v) (hx : 1 < v x) (hy : y ≠ 0)
    (he : y^2 = x^3+algebraMap F M A*x+algebraMap F M B) :
    2*placeOrder v y = 3*placeOrder v x := by
  let j := algebraMap F M
  have hh : v (y^2) = v (x^3) := by
    apply v.map_eq_of_sub_lt
    rw [show y^2-x^3 = j A*x+j B by rw [he]; ring,map_pow]
    have hn : v x < v x^3 := by
      simpa only [pow_one] using pow_lt_pow_right₀ hx (show 1 < (3:ℕ) by decide)
    exact (v.map_add_le (val_mul_bound (hv.2 A) le_rfl) ((hv.2 B).trans hx.le)).trans_lt hn
  rw [← order_square v hy,placeOrder,hh]
  exact (show placeOrder v (x^3) = 3*placeOrder v x by
    simpa only [zpow_natCast] using order_zpow v x ((3:ℕ):ℤ))

theorem regular_short [IsAlgClosed F] [CharZero M] (h : CurveField F M)
    {d : Derivation F M M} (hd : d ≠ 0) (hs : SmoothShort A B) (hy : y ≠ 0)
    (he : y^2 = x^3+algebraMap F M A*x+algebraMap F M B) : RegularForm d (d x/y) := by
  intro v hv
  rcases le_or_gt (v x) 1 with hx|hx
  · rcases le_or_gt 1 (v y) with hh|hh
    · rw [v.map_div]
      exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hh)).mpr
        ((h.uniformizer_bound hv hv.parameter d hx).trans (le_mul_of_one_le_right zero_le' hh))
    have h₁ := val_short_unit h hv hs hx hh he
    have h₂ : v (2:M) ≤ 1 := by simpa only [map_ofNat] using hv.2 (2:F)
    have hh' := val_mul_bound h₂ (h.uniformizer_bound hv hv.parameter d hh.le)
    have hr := InvariantForm.speed d (d.map_algebraMap A) (d.map_algebraMap B) he (Or.inl hy)
    rw [hr.second,map_mul,h₁,one_mul] at hh'
    exact hh'
  exact at_pole h hd hv hx hy (val_short_pole hv hx hy he)

end Septic.Descent
