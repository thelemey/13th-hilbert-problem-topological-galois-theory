import Septic.QuarticMotionShrinkDisc

/-! Записка 62. §9. Голоморфная карта базы задаёт гомоморфизм в алгебру ограниченных функций. -/
namespace Septic.QuarticMotion
open Set Function Metric
open scoped Classical Topology
variable {R M : Type} [CommRing R] [Algebra ℂ R] [Field M] [Algebra R M]
    {U : Set (Fin 3 → ℂ)} {c : ℂ} {χ : (Fin 3 → ℂ) → R →ₐ[ℂ] ℂ}

def RegularOnChart (χ : (Fin 3 → ℂ) → R →ₐ[ℂ] ℂ) (U : Set (Fin 3 → ℂ)) :=
  ∀ r : R, ∀ u ∈ U, DifferentiableAt ℂ (fun v => χ v r) u

def InChart (c : ℂ) (U : Set (Fin 3 → ℂ)) :=
  MapsTo (fun v => c • v) (closedBall (0 : Fin 3 → ℂ) 1) U

noncomputable def scaleChart (c : ℂ) : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  c • ContinuousLinearMap.id ℂ _

noncomputable def discMap (hχ : RegularOnChart χ U) (hc : InChart c U) :
    R →ₐ[ℂ] boundedAlgebra where
  toFun r := by
    refine ⟨fun z => χ (c • z.val) r,?_⟩
    apply bounded_disc (f:=fun v => χ (c • v) r)
    intro v hv
    exact (hχ r _ (hc hv)).comp v (scaleChart c).differentiableAt
  map_zero' := bounded_ext fun z => map_zero (χ (c • z.val))
  map_one' := bounded_ext fun z => map_one (χ (c • z.val))
  map_mul' r s := bounded_ext fun z => map_mul (χ (c • z.val)) r s
  map_add' r s := bounded_ext fun z => map_add (χ (c • z.val)) r s
  commutes' a := bounded_ext fun z => (χ (c • z.val)).commutes a

theorem point_discMap (hχ : RegularOnChart χ U) (hc : InChart c U)
    (z : punctured) (r : R) : atPoint z (discMap hχ hc r) = χ (c • z.val) r := rfl

end Septic.QuarticMotion
