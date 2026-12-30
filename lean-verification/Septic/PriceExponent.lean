import Septic.PriceOrbitDegree

/-! Записка 58. §3. Делимость на порядок группы, делённый на экспоненту, для инвариантного дивизора. -/
namespace Septic.Price
open Finset Module IntermediateField MvPolynomial
open scoped Classical WithZero IntermediateField
variable {k D : Type} [Field k] [Field D] [Algebra k D] {z : D} {v : Valuation D ℤᵐ⁰}
    {S : Finset (Valuation D ℤᵐ⁰)} {A B : Valuation D ℤᵐ⁰ → ℕ}
variable {G : Type} [Group G] {τ : G →* (D ≃ₐ[k] D)}
    {r : ℕ} {a : D}

open MulAction Ninety Pic
open scoped Septic.Ninety
variable [Finite G] [IsAlgClosed k] [CharZero k] [CharZero D]

theorem Bundle.divides (hc : CurveField k D) (hu : Function.Injective τ)
    (h : Bundle τ r) : Nat.card G ∣ r * Monoid.exponent G := by
  let F := fixedField τ.range
  letI : Finite τ.range := Finite.of_surjective τ.rangeRestrict τ.rangeRestrict_surjective
  letI : FiniteDimensional F D :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield τ.range D) D)
  let π : G ≃* (D ≃ₐ[F] D) :=
    (MonoidHom.ofInjective hu).trans (FixedPoints.toAlgAutMulEquiv τ.range D)
  have he : Monoid.exponent G ∣ Nat.card G := Group.exponent_dvd_nat_card
  have hn : 0 < Monoid.exponent G := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have hd (w : Place k D) :
      Nat.card G / Monoid.exponent G ∣ Nat.card (orbit (D ≃ₐ[F] D) w) := by
    apply divisor_of_product he hn
    obtain ⟨g,hg⟩ := generator (D:=F) (w:=w) hc
    have hi : Nat.card (inertia F w) ∣ Monoid.exponent G := by
      rw [← hg,Monoid.exponent_eq_of_mulEquiv π]
      exact (Monoid.order_dvd_exponent g).trans
        (Monoid.exponent_dvd_of_monoidHom (inertia F w).subtype Subtype.val_injective)
    have hh := Nat.mul_dvd_mul_left (Nat.card (orbit (D ≃ₐ[F] D) w)) hi
    rw [orbit_card,← Nat.card_congr π.toEquiv] at hh
    exact hh
  have hs := Nat.mul_dvd_mul_right (Monoid.exponent G) (h.orbits π (fun _ _ => rfl) hd)
  rwa [Nat.div_mul_cancel he] at hs

theorem Bundle.exponent (hc : CurveField k D) (hu : Function.Injective τ)
    (h : Bundle τ r) : Nat.card G / Monoid.exponent G ∣ r :=
  divisor_of_product Group.exponent_dvd_nat_card
    (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite) (h.divides hc hu)

end Septic.Price
