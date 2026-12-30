import Septic.CurveIndexFreeInvariant
import Septic.CurveIndexStandardSharp
import Septic.PriceSevenAction
import Septic.CurveIndexOrbitLengths
import Septic.PolynomialCriterion

/-! Записка 04. §4. Граница 120 из одного точного действия на кривой и эквивариантности карты. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
variable {x : Label → D} {ρ : A7 →* (D ≃ₐ[k] D)} {i l : Label}
variable [IsAlgClosed k] [CharZero k] [CharZero D]

theorem permuted_lower (h : CurveField k D) (hi : Function.Injective ρ)
    (hd : Degree k f m) (hp : 0 < m) (hf : Preserved ρ f)
    (hx : ∀ r, x r ∈ divisorSpace k f) (hz : ∀ r, x r ≠ 0)
    (ht : Transcendental k (x i / x l))
    (he : ∀ g r, ρ g (x r) = x (g.val r)) : 120 ≤ m := by
  letI : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  let F := fixedField ρ.range
  letI : FiniteDimensional F D :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield ρ.range D) D)
  let π : A7 ≃* Deck F :=
    (MonoidHom.ofInjective hi).trans (FixedPoints.toAlgAutMulEquiv ρ.range D)
  let φ := A7.subtype.comp π.symm.toMonoidHom
  have ho := lengths_from_action (φ:=φ) (alt:=true) h
    (Subtype.val_injective.comp π.symm.injective) (fun _ g => (π.symm g).property)
  rw [Nat.card_congr π.symm.toEquiv,order_A7] at ho
  refine standard_sharp h hd (Price.signed_action (φ:=φ) hx ?_ ?_) ho hz hp ht
  · intro g w
    have hh : g • w = translate (ρ (π.symm g.symm)) w := by
      apply Subtype.ext
      apply Valuation.ext
      intro y
      change w.val (g.symm y) = w.val (π (π.symm g.symm) y)
      rw [π.apply_symm_apply]
    rw [hh,hf]
  intro g
  left
  intro r
  have hh : π (π.symm g) (x r) = x (φ g r) := he (π.symm g) r
  rwa [π.apply_symm_apply] at hh

theorem projective_lower (h : CurveField k D) (hi : Function.Injective ρ)
    (hd : Degree k f m) (hx : FreeCoordinates k f x)
    (ht : Transcendental k (x i / x l))
    (he : ProjectiveAction ρ A7.subtype x) : 120 ≤ m := by
  obtain ⟨y,b,hd',hp,hf,hs,hz,ht',he'⟩ :=
    normalize_projective h hd hi he moveLabel hx ht
  exact permuted_lower h hi hd' hp hf hs hz ht' he'

end Septic.CurveIndex
