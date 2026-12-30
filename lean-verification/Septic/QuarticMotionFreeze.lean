import Septic.QuarticMotionTaylorCanonical

/-! Записка 62. §9. Обнуление части координат и вычисление следов непрерывного продолжения. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}
open MvPowerSeries
variable {f : (Fin 3 → ℂ) → ℂ} {s : Set (Fin 3)}

def unitPoly : Set (Fin 3 → ℂ) := {u | ∀ i, ‖u i‖ < 1}

noncomputable def freeze (s : Set (Fin 3)) (u : Fin 3 → ℂ) (i : Fin 3) :=
  if i ∈ s then (0 : ℂ) else u i

theorem freeze_continuous (s : Set (Fin 3)) : Continuous (freeze s) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ s
  · simp only [freeze,if_pos hi]
    exact continuous_const
  simp only [freeze,if_neg hi]
  exact continuous_apply _

theorem freeze_insert (s : Set (Fin 3)) (u : Fin 3 → ℂ) (i : Fin 3) :
    freeze s (update u i 0) = freeze (insert i s) u := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [freeze]
  simp [freeze,hj]

theorem freeze_point (s : Set (Fin 3)) (z : punctured) :
    freeze s z.val ∈ unitPoly := by
  intro j
  by_cases hj : j ∈ s
  · simp [freeze,hj]
  simpa only [freeze,if_neg hj] using (z.property j).2

theorem trace_freeze (hc : ∀ u ∈ unitPoly, ContinuousAt f u)
    (he : ∀ z, atPoint z F = f (freeze s z.val)) (i : Fin 3) (z : punctured) :
    atPoint z (axisTrace i F) = f (freeze (insert i s) z.val) := by
  have hd : Continuous (fun w : ℂ => update z.val i w) := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j
      simp only [update_self]
      exact continuous_id
    simp only [update_of_ne hj]
    exact continuous_const
  have hu : freeze s (update z.val i 0) ∈ unitPoly := by
    rw [freeze_insert]
    exact freeze_point _ _
  have ht := (hc _ hu).comp (x:=(0 : ℂ)) ((freeze_continuous s).comp hd).continuousAt
  apply tendsto_nhds_unique (axisTrace_spec i F z)
  rw [← freeze_insert]
  apply (ht.continuousWithinAt (s:={0}ᶜ)).tendsto.congr'
  filter_upwards [near_hole] with w hw
  rw [he,slide_val hw]
  rfl

end Septic.QuarticMotion
