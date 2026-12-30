import Septic.QuarticMotionJacobianParameters
import Septic.QuarticMotionChartByTangents
import Septic.QuarticMotionPointEquations
import Septic.QuarticMotionSplitting

/-! Записка 62. §9. Образ инъективного дифференциала в точке с четырьмя значениями. -/
namespace Septic.QuarticMotion
open MvPowerSeries
open scoped Classical ENat
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {τ : R →ₐ[k] MvPowerSeries (Fin 3) k} {e : R →ₐ[k] k}
  {l : MvPolynomial (Fin 3) k →ₐ[k] R} {n : ℕ} {a b : R}
open Finset Module
variable [CharZero k] {X : Label → R}

noncomputable def onLabels (X : Label → R) :
    (R →ₗ[k] k) →ₗ[k] (Label → k) where
  toFun D := D ∘ X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem chart_image (hc : ∀ a, constantCoeff (τ a) = e a)
    (hp : ∏ i, X i = -1) (hs : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∑ i, X i ^ j = 0)
    (hf : (univ.image (e ∘ X)).card = 4)
    (hi : Function.Injective ((onLabels X).comp (tangentImage τ)))
    (D : R →ₗ[k] k) (hD : AtPoint e D) :
    ∃ v, onLabels X (tangentImage τ v) = onLabels X D := by
  let B := LinearMap.ker (means (e ∘ X))
  have hb (v : Fin 3 → k) : onLabels X (tangentImage τ v) ∈ B :=
    LinearMap.mem_ker.mpr (zero_means.mpr ((tangentImage_at hc v).blocks hp hs hf))
  let T := ((onLabels X).comp (tangentImage τ)).codRestrict B hb
  have ht : Function.Injective T := fun _ _ he => hi (congrArg Subtype.val he)
  have he : finrank k (Fin 3 → k) = finrank k B := by
    rw [finrank_pi,Fintype.card_fin]
    exact (inner_dimension hf).symm
  have hm : onLabels X D ∈ B := LinearMap.mem_ker.mpr (zero_means.mpr (hD.blocks hp hs hf))
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp ht
    ⟨_,hm⟩
  exact ⟨v,congrArg Subtype.val hv⟩

end Septic.QuarticMotion
