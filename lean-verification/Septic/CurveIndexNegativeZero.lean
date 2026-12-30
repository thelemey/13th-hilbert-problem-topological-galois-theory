import Septic.CurveIndexZeroOrbit

/-! Записка 04. §6. Действие знаком заставляет сечение обращаться в нуль при чётном коэффициенте. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
variable [IsAlgClosed k] [CharZero k] [FiniteDimensional F D]

theorem negative_zero (h : CurveField k D)
    (t : inertia F w) (ho : orderOf t = 2)
    (hz : z ≠ 0) (hs : z ∈ divisorSpace k f) (ht : t.val z = -z)
    (he : f w.val % 2 = 0) : 1 ≤ zeros f z w := by
  obtain ⟨χ,_,hχ⟩ := tame h F w
  have hc : χ t ^ (2:ℕ) = 1 := by rw [← map_pow,← ho,pow_orderOf_eq_one,map_one]
  have hh := hχ t z hz
  rw [ht,neg_div,div_self hz] at hh
  have hn : Value w (-1) (-1) := by simpa only [zero_sub] using vsub (vzero w) (vone w)
  have hu := Ninety.unique hh hn
  by_contra hl
  have hm := zeros_order (w:=w) hz hs
  have ha : placeOrder w.val z = 2 * (placeOrder w.val z / 2) := by omega
  rw [ha,zpow_mul,show χ t ^ (2:ℤ) = 1 by exact (zpow_natCast (χ t) 2).trans hc,one_zpow] at hu
  norm_num at hu

omit [IsAlgClosed k] [CharZero k] [FiniteDimensional F D] in
theorem signed_translate (π : G ≃* (D ≃ₐ[F] D)) (hπ : ∀ g y, π g y = τ g y)
    (t : inertia F w) {g b : G} (hg : g⁻¹ * π.symm t.val * g = b)
    (hb : τ b z = -z) : t.val (τ g z) = -(τ g z) := by
  have hh : π.symm t.val * g = g * b := by rw [← hg,← mul_assoc,mul_inv_cancel_left]
  rw [← π.apply_symm_apply t.val,hπ,← AlgEquiv.mul_apply,← map_mul,hh,
    map_mul,AlgEquiv.mul_apply,hb,map_neg]

end Septic.CurveIndex
