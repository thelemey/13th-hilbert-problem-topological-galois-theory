import Septic.QuarticMotionHolomorphicLift
import Septic.QuarticMotionMonicBound

/-! Записка 62. §9. Ограниченность целых функций на накрытии. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function Topology
open scoped Classical
variable {Y : Type} [TopologicalSpace Y] {p : Y → punctured}
  {m : ℕ} {hm : 0 < m} {i : Fin 3} {z : punctured} {w : ℂ}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {a : R →+* boundedAlgebra} {b : Y → S →+* ℂ}

open scoped NNReal

def Above (p : Y → punctured) (a : R →+* boundedAlgebra) (b : Y → S →+* ℂ) : Prop :=
  ∀ y r, b y (algebraMap R S r) = atPoint (p y) (a r)

theorem function_bound (F : boundedAlgebra) :
    ∃ B : ℝ≥0, ∀ z, ‖atPoint z F‖₊ ≤ B := by
  obtain ⟨f,C,hf,ef⟩ := (show HasRepresentative F.val from F.property)
  refine ⟨Real.toNNReal C,fun z => ?_⟩
  change ‖F.val z‖ ≤ (Real.toNNReal C : ℝ)
  rw [← ef]
  exact (hf.bounded _ (poly_point z)).trans (Real.le_coe_toNNReal _)

omit [TopologicalSpace Y] in
theorem Above.bound (h : Above p a b) {x : S} (hi : IsIntegral R x) :
    ∃ B : ℝ, ∀ y, ‖b y x‖ ≤ B := by
  have hb (r : R) : ∃ B : ℝ≥0, ∀ y, ‖b y (algebraMap R S r)‖₊ ≤ B := by
    obtain ⟨B,hB⟩ := function_bound (a r)
    exact ⟨B,fun y => by rw [h]; exact hB _⟩
  obtain ⟨B,hB⟩ := integral_uniform hi b hb
  exact ⟨B,fun y => hB y⟩

end Septic.QuarticMotion
