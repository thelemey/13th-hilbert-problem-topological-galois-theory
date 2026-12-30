import Septic.CurveIndexZeroDifference
import Septic.CurveIndexSmallWeight

/-! Записка 04. §4. Групповая сумма кратностей нуля над одной точкой кривой. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}

theorem moved_zero (π : G ≃* (D ≃ₐ[F] D)) (hπ : ∀ g y, π g y = τ g y)
    (hf : Preserved τ f) (w : Point k D) (g : G) :
    zeros f (τ g z) w = zeros f z ((π g)⁻¹ • w) := by
  have he : (π g)⁻¹ • w = translate (τ g) w := by
    apply Subtype.ext
    apply Valuation.ext
    intro x
    exact congrArg w.val (hπ g x)
  rw [he,zeros,zeros,hf g w]
  rfl

theorem zeros_sum [Fintype G] (π : G ≃* (D ≃ₐ[F] D)) (hπ : ∀ g y, π g y = τ g y)
    (hf : Preserved τ f) (w : Point k D) {T : Finset (Point k D)}
    (ht : ∀ y, 0 < zeros f z y → y ∈ T) (he : ∑ y ∈ T, zeros f z y = m) :
    (∑ g : G, zeros f (τ g z) w) ≤ Nat.card (inertia F w) * m := by
  letI : Fintype (D ≃ₐ[F] D) := Fintype.ofEquiv _ π.toEquiv
  let e := π.toEquiv.trans (Equiv.inv _)
  have hc : (∑ g : G, zeros f (τ g z) w) = ∑ σ : D ≃ₐ[F] D, zeros f z (σ • w) :=
    (sum_congr rfl fun g _ => moved_zero π hπ hf w g).trans
      (Equiv.sum_comp e (fun σ => zeros f z (σ • w)))
  rw [hc,← he]
  exact orbit_weight _ w (zeros f z) ht

theorem zeros_generator (π : G ≃* (D ≃ₐ[F] D)) (hπ : ∀ g y, π g y = τ g y)
    (w : Point k D) (t : inertia F w) :
    zeros f (τ (π.symm t.val) z) w = zeros f (τ 1 z) w := by
  have hh : π (π.symm t.val) z = t.val z := by rw [π.apply_symm_apply]
  rw [zeros,zeros,map_one,AlgEquiv.one_apply,placeOrder,placeOrder,← hπ,hh,
    Ninety.invariant]

end Septic.CurveIndex
