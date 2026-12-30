import Septic.PriceMaxPoles
import Septic.PriceCurveSlope

/-! Записка 58. §2. Степень дивизора полюсов коэффициентов равна степени композита. -/
namespace Septic.Price
open MvPolynomial Finset Module IntermediateField
open scoped Classical WithZero IntermediateField
variable {k M ι J : Type} [Field k] [Field M] [Algebra k M] [Fintype J]
    {U : IntermediateField k M} {x : ι → M}
variable {m : MonomialOrder ι} {p : MvPolynomial ι U} {z : U}
    {S : Finset (Valuation U ℤᵐ⁰)}

theorem pole_degree [FiniteDimensional (adjoin k (Set.range x)) M]
    [IsAlgClosed k] [CharZero M] (hi : AlgebraicIndependent k x) (h : CurveField k U)
    (hp : m.leadingCoeff p = 1) (hq : ∀ q, aeval x q = 0 ↔ p ∣ q)
    (hd : ∀ w : Point k U, Size p w.val (max 1 (w.val z)))
    (hs : ∀ w ∈ S, CurvePlace k w) (hz : Supported k S z) :
    mapDegree S id z = finrank (adjoin k (Set.range x))
      (adjoin (adjoin k (Set.range x)) (U : Set M)) := by
  obtain ⟨I,_,u,hn,hu⟩ := width_basis hi U
  obtain ⟨A,C,ha,hh⟩ := curve_slope h u hs hz
  rw [← width_degree]
  refine computed_width (v:=fun w : Point k U => w.val) (d:=fun w => max 1 (w.val z))
    (A:=cap k A) point_bound hd hp hq hu hn ha ?_ (C₀:=0) (C₁:=C) ?_ ?_
  · intro t
    rw [← space_eq k A z t]
    exact (hh t).1
  · intro t
    rw [add_zero,← space_eq k A z t]
    exact (hh t).2.1
  intro t
  rw [← space_eq k A z t]
  exact (hh t).2.2

end Septic.Price
