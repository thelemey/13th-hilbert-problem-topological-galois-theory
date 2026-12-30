import Septic.QuarticMotionPolyDomain

/-! Записка 62. §9. Ограничение на координатную плоскость через предел. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {s : Set (Fin 3)} {i j : Fin 3} {z : Fin 3 → ℂ} {w : ℂ}
  {f g : (Fin 3 → ℂ) → ℂ} {B : ℝ}

noncomputable def axisValue (i : Fin 3) (f : (Fin 3 → ℂ) → ℂ) (z : Fin 3 → ℂ) :=
  fillZero (fun w => f (update z i w)) 0

theorem poly_mono {t : Set (Fin 3)} (h : s ⊆ t) : polyDomain s ⊆ polyDomain t :=
  fun _ hz i => axis_mono h (hz i)

theorem axis_other (h : j ≠ i) : axisDomain (insert i s) j = axisDomain s j := by
  simp [axisDomain,h]

theorem PolyBound.value (h : PolyBound f B s) (i : Fin 3) :
    PolyBound (axisValue i f) B (insert i s) := by
  constructor
  · intro z hz j
    by_cases hj : j = i
    · subst j
      simp only [axisValue,update_idem]
      exact differentiableOn_const _
    rw [axis_other hj]
    let F : ℂ → ℂ → ℂ := fun u w => f (update (update z j w) i u)
    apply slice_regular (F:=F) (B:=B) axis_open
    · intro w hw
      rw [← axis_other hj] at hw
      exact h.slice (poly_update hz hw)
    intro u hu
    simpa only [F,update_comm hj] using h.regular _ (poly_drop hz hu) j
  exact fun z hz => (h.slice hz).bound (mem_ball_self one_pos)

theorem PolyBound.mono {t : Set (Fin 3)} (h : PolyBound f B t) (hst : s ⊆ t) :
    PolyBound f B s :=
  ⟨fun z hz i => (h.regular z (poly_mono hst hz) i).mono (axis_mono hst),
    fun z hz => h.bounded z (poly_mono hst hz)⟩

end Septic.QuarticMotion
