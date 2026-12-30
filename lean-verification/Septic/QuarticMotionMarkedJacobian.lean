import Septic.QuarticMotionChartImage
import Septic.QuarticMotionInputSpans

/-! Записка 62. §9. В точке с четырьмя значениями достаточно инъективности на семи координатах. -/
namespace Septic.QuarticMotion
open Finset Motions MvPowerSeries
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k] [CharZero M]
    {a b z : M} {x : Label → M} {e : Algebra.adjoin k (Set.range x) →ₐ[k] k}
    {τ : Algebra.adjoin k (Set.range x) →ₐ[k] MvPowerSeries (Fin 3) k}

set_option maxHeartbeats 800000 in
theorem marked_jacobian (hx : RootLabels a b z x)
    (hf : (univ.image (e ∘ affineLabel k x)).card = 4)
    (hc : ∀ a, constantCoeff (τ a) = e a)
    (hi : Function.Injective ((onLabels (affineLabel k x)).comp (tangentImage τ))) :
    ∃ l, FirstOrderChart e τ l := by
  let R := Algebra.adjoin k (Set.range x)
  let X := affineLabel k x
  have hp : ∏ i, X i = -1 := by
    apply (show Function.Injective R.val from Subtype.val_injective)
    rw [map_prod,map_neg,map_one]
    exact input_product hx
  have hs (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) : ∑ i, X i ^ j = 0 := by
    apply (show Function.Injective R.val from Subtype.val_injective)
    simp only [map_sum,map_pow,map_zero]
    exact hamilton_powers (septic_hamilton hx) j hj hj'
  have hu : Function.Injective (tangentImage τ) :=
    fun _ _ he => hi (congrArg (onLabels X) he)
  obtain ⟨q,hq,hq'⟩ := independent_parameters hc hu
  refine ⟨_,first_by_tangents hc ?_ q hq hq'⟩
  intro D hD
  obtain ⟨v,hv⟩ := chart_image hc hp hs hf hi D hD
  have ht : AtPoint e (tangentImage τ v - D) := by
    intro u w
    simp only [LinearMap.sub_apply,(tangentImage_at hc v) u w,hD u w]
    ring
  refine ⟨v,sub_eq_zero.mp (LinearMap.ext (point_vanish ht ?_))⟩
  rintro y ⟨m,hm⟩
  rw [show y = X m from Subtype.ext hm.symm,LinearMap.sub_apply,sub_eq_zero]
  exact congrFun hv m

end Septic.QuarticMotion
