import Septic.PriceExponent
import Septic.PriceSource

/-! Записка 58. §3. Делимость каждой допустимой степени для произвольного точного линейного представления. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {k Ω P M : Type} [Field k] [Field Ω] [Field P] [Field M]
    [Algebra k Ω] {E : IntermediateField k Ω}
variable {G : Type} [Group G] [Finite G] [Algebra k P]
    {j : P →ₐ[k] Ω} {ρ : G →* (P ≃ₐ[k] P)}
variable {n : ℕ} {x : Fin n → P} {f : GroupAt j E →* G}

theorem general_divisor [IsAlgClosed k] [CharZero k] [CharZero Ω]
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hl : LinearAction ρ x)
    (he : base ρ j ≤ E) (hp : 0 < extensionDegree (base ρ j) E)
    (hd : FullDescent ρ j he 1) :
    Nat.card G / Monoid.exponent G ∣ extensionDegree (base ρ j) E := by
  obtain ⟨_,hm,hs,φ,hφ,hc,hh,h⟩ := reduction hu he hp hd
  apply divisor_of_product Group.exponent_dvd_nat_card
    (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite)
  rw [hh.degree,mul_assoc]
  rcases h with ⟨hb,_⟩|⟨U,hU⟩
  · rw [hb,Subgroup.index_bot]
    exact dvd_mul_right _ _
  obtain ⟨τ,hτ,_,hb⟩ := hc.bundle hi ht hl hs hU
  have hw : Nat.card φ.range ∣ sheets j E * Monoid.exponent G := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv]
    exact (hb.divides hU.curve hτ).trans
      (Nat.mul_dvd_mul_left _ (Monoid.exponent_dvd_of_monoidHom φ hφ))
  have hz := Nat.mul_dvd_mul_left φ.range.index hw
  rwa [φ.range.index_mul_card] at hz

end Septic.Price
