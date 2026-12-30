import Septic.CurveIndexWeighted
import Septic.CurveIndexFreeAvoid
import Septic.NinetySeparate

/-! Записка 04. §7. Отсутствие базисных точек у инвариантных гиперплоскостей. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Module IntermediateField Ninety
open scoped Classical IntermediateField WithZero
variable {F P T : Type} [Field F] [Field P] [Field T]
    [Algebra F P] [Algebra F T] [Algebra P T] [IsScalarTower F P T]
    {τ : A7 →* (P ≃ₐ[F] P)} {x : Label → T}
open Price Pic
variable {K : Type} [Field K] [Algebra F K] [Algebra P K] [Algebra K T]
    [IsScalarTower F P K] [IsScalarTower F K T] [IsScalarTower P K T]
    {f : Valuation T ℤᵐ⁰ → ℤ} {m : ℕ}

omit [Algebra F K] [IsScalarTower F P K] [IsScalarTower F K T] in
theorem weighted_mem (hx : ∀ i, x i ∈ divisorSpace K f) (a : P) :
    weighted τ x a ∈ divisorSpace K f := by
  rw [weighted_eq]
  refine Submodule.sum_mem _ (fun g _ => ?_)
  rw [IsScalarTower.algebraMap_apply P K T,← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hx _)

omit [Algebra F K] [IsScalarTower F P K] [IsScalarTower F K T] in
theorem weighted_free (hi : Function.Injective τ) (hx : FreeCoordinates K f x)
    (hz : ∀ i, x i ≠ 0) (w : Point K T) : ∃ a : P, AtBound f w (weighted τ x a) := by
  obtain ⟨i,hi'⟩ := hx.2 w
  obtain ⟨g,hg⟩ := moveLabel 0 i
  let ψ := fun r : A7 => (algebraMap P K).comp (τ r).toAlgHom.toRingHom
  have hp : Function.Injective ψ := by
    intro g l h
    apply hi
    apply AlgEquiv.ext
    intro a
    exact (algebraMap P K).injective (DFunLike.congr_fun h a)
  by_contra! hn
  let u := fun r : A7 => x (r • (0:Label))
  have hs (a : P) : ∑ r, ψ r a • u r ∈ vanishingAt f w := by
    have he : ∑ r, ψ r a • u r = weighted τ x a := by
      rw [weighted_eq]
      apply sum_congr rfl
      intro r _
      rw [Algebra.smul_def,IsScalarTower.algebraMap_apply P K T]
      rfl
    rw [he]
    exact lt_of_le_of_ne (weighted_mem (τ:=τ) (hx.sections hz) a w) (hn a)
  have he : w.val (u g) < WithZero.exp (f w.val) := separate ψ hp u _ hs g
  rw [show u g = x i from congrArg x hg] at he
  exact he.ne (at_bound.mpr ⟨hz _,hi'⟩)

theorem weighted_degree [CharZero T] [IsAlgClosed K] [Infinite F]
    (h : CurveField K T) (hi : Function.Injective τ) (hd : Degree K f m) (hm : 0 < m)
    (hx : FreeCoordinates K f x) (hz : ∀ i, x i ≠ 0) :
    ∃ a b : P, weighted τ x a ≠ 0 ∧ Transcendental K (weighted τ x b / weighted τ x a) ∧
      finrank K⟮weighted τ x b / weighted τ x a⟯ T = m := by
  obtain ⟨_,_,he⟩ := zeros_degree h hd (hz 0) (hx.sections hz 0)
  obtain ⟨w,_,_⟩ := exists_ne_zero_of_sum_ne_zero (he.trans_ne hm.ne')
  exact choose_pair h hd hm (weighted_mem (hx.sections hz)) (weighted_free hi hx hz) w

end Septic.CurveIndex
