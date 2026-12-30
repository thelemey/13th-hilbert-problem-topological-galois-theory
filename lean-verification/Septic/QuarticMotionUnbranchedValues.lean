import Septic.QuarticMotionUnbranched
import Septic.QuarticMotionLocalSection
import Septic.QuarticMotionHolomorphicLift

/-! Записка 62. §9. Голоморфные выражения на пространстве точек целого замыкания. -/
namespace Septic.QuarticMotion
open Set Filter Function Topology
open scoped Classical Topology
variable {R M : Type} [CommRing R] [Field M] [Algebra R M] {α : R →+* boundedAlgebra}

theorem Unbranched.regular (h : Unbranched α M) (a : integralClosure R M) :
    LocalExpression LiftedPoint.base (fun y : LiftedPoint α M => y.value a) := by
  intro y
  obtain ⟨H⟩ := h y.base
  obtain ⟨i,hi,_⟩ := H.exhausts y H.center
  obtain ⟨f,hf,he⟩ := H.analytic i a
  refine ⟨f,hf ⟨y.base,H.center⟩,?_⟩
  have hn := section_near h.cover.1 H.openSet (H.sheet i) (H.continuous i)
    (H.projects i) ⟨y.base,H.center⟩
  rw [hi] at hn
  filter_upwards [hn] with t ht
  obtain ⟨u,rfl⟩ := ht
  rw [he,H.projects]

end Septic.QuarticMotion
