import Septic.QuarticMotionFreeze
import Septic.QuarticMotionSliceSlide

/-! Записка 62. §9. Переход от произвольной окрестности к единичному полидиску с меньшим радиусом. -/
namespace Septic.QuarticMotion
open Set Function Metric
open scoped Classical Topology
variable {R M : Type} [CommRing R] [Algebra ℂ R] [Field M] [Algebra R M]
    {U : Set (Fin 3 → ℂ)} {c : ℂ} {χ : (Fin 3 → ℂ) → R →ₐ[ℂ] ℂ}

theorem poly_closed {v : Fin 3 → ℂ} (hv : v ∈ unitPoly) :
    v ∈ closedBall (0 : Fin 3 → ℂ) 1 := by
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => (hv i).le

theorem punctured_closed (z : punctured) :
    z.val ∈ closedBall (0 : Fin 3 → ℂ) 1 :=
  poly_closed (fun i => (z.property i).2)

theorem shrink_disc (h : U ∈ 𝓝 (0 : Fin 3 → ℂ)) :
    ∃ c : ℂ, c ≠ 0 ∧ MapsTo (fun v => c • v) (closedBall 0 1) U := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp h
  have hh : 0 < r / 2 := half_pos hr
  refine ⟨(r/2 : ℝ),by exact_mod_cast hh.ne',fun v hv => hu ?_⟩
  rw [mem_closedBall,dist_zero_right] at hv
  rw [mem_ball,dist_zero_right,norm_smul,Complex.norm_real,Real.norm_of_nonneg hh.le]
  exact (mul_le_of_le_one_right hh.le hv).trans_lt (half_lt_self hr)

theorem bounded_disc {f : (Fin 3 → ℂ) → ℂ}
    (h : ∀ v ∈ closedBall (0 : Fin 3 → ℂ) 1, DifferentiableAt ℂ f v) :
    HasRepresentative (fun z => f z.val) := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Fin 3 → ℂ) 1).exists_bound_of_continuousOn
    (f:=f) (fun v hv => (h v hv).continuousAt.continuousWithinAt)
  apply has_of_slides _ B (fun z => hB _ (punctured_closed z))
  intro z i w hw
  exact (h _ (punctured_closed (slide z i w))).comp w (slide_differentiable hw)

end Septic.QuarticMotion
