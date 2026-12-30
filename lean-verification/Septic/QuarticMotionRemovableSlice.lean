import Mathlib.Analysis.Complex.RemovableSingularity

/-! Записка 62. §9. Устранение прокола на одном срезе с сохранением равномерной оценки. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {f : ℂ → ℂ} {B : ℝ} {z : ℂ}

def hole : Set ℂ := ball (0 : ℂ) 1 \ {0}

theorem mem_hole : z ∈ hole ↔ ‖z‖ < 1 ∧ z ≠ 0 := by
  simp [hole,mem_ball]

theorem near_hole : hole ∈ 𝓝[≠] (0 : ℂ) :=
  inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ one_pos)) self_mem_nhdsWithin

theorem hole_open : IsOpen hole := isOpen_ball.sdiff isClosed_singleton

noncomputable def fillZero (f : ℂ → ℂ) := update f 0 (limUnder (𝓝[≠] (0 : ℂ)) f)

theorem fill_agrees (hz : z ∈ hole) : fillZero f z = f z :=
  update_of_ne (mem_hole.mp hz).2 _ _

structure BoundedSlice (f : ℂ → ℂ) (B : ℝ) : Prop where
  regular : DifferentiableOn ℂ f hole
  bounded : ∀ z ∈ hole, ‖f z‖ ≤ B

theorem BoundedSlice.fills (h : BoundedSlice f B) :
    DifferentiableOn ℂ (fillZero f) (ball 0 1) := by
  apply Complex.differentiableOn_update_limUnder_of_bddAbove
    (ball_mem_nhds _ one_pos) h.regular
  refine ⟨B,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact h.bounded z hz

theorem BoundedSlice.bound (h : BoundedSlice f B) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖fillZero f z‖ ≤ B := by
  by_cases hn : z = 0
  · subst z
    have hc : ContinuousAt (fillZero f) 0 :=
      (h.fills.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
    apply le_of_tendsto (hc.norm.continuousWithinAt (s:={0}ᶜ))
    filter_upwards [near_hole] with w hw
    rw [fill_agrees hw]
    exact h.bounded w hw
  have hh : z ∈ hole := ⟨hz,hn⟩
  rw [fill_agrees hh]
  exact h.bounded z hh

end Septic.QuarticMotion
