import Septic.QuarticMotionTraceLimit
import Septic.QuarticMotionDiskPower

/-! Записка 62. §9. Голоморфные срезы на произведении проколотых дисков. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function Topology
open scoped Classical
variable {Y : Type} [TopologicalSpace Y] {p : Y → punctured}
  {m : ℕ} {hm : 0 < m} {i : Fin 3} {z : punctured} {w : ℂ}

theorem slide_differentiable (hw : w ∈ hole) :
    DifferentiableAt ℂ (fun u => (slide z i u).val) w := by
  apply differentiableAt_pi.mpr
  intro j
  have he : (fun u => (slide z i u).val j) =ᶠ[𝓝 w] (fun u => update z.val i u j) := by
    filter_upwards [hole_open.mem_nhds hw] with u hu
    rw [slide_val hu]
  apply DifferentiableAt.congr_of_eventuallyEq _ he
  by_cases hj : j = i
  · subst j
    simp only [update_self]
    exact differentiableAt_id
  simp only [update_of_ne hj]
  exact differentiableAt_const _

theorem slide_continuous (hw : w ∈ hole) : ContinuousAt (slide z i) w :=
  IsInducing.subtypeVal.continuousAt_iff.mpr (slide_differentiable hw).continuousAt

theorem power_slide_differentiable (hm : 0 < m) (hw : w ∈ hole) :
    DifferentiableAt ℂ (fun u => (diskPower hm (slide z i u)).val) w := by
  apply differentiableAt_pi.mpr
  intro j
  exact (differentiableAt_pi.mp (slide_differentiable (z:=z) (i:=i) hw) j).pow m

theorem has_of_slides (F : punctured → ℂ) (B : ℝ)
    (hb : ∀ z, ‖F z‖ ≤ B)
    (hr : ∀ z i, ∀ w ∈ hole, DifferentiableAt ℂ (fun u => F (slide z i u)) w) :
    HasRepresentative F := by
  let f : (Fin 3 → ℂ) → ℂ := fun z => if h : z ∈ punctured then F ⟨z,h⟩ else 0
  have he (z : punctured) : f z.val = F z := by simp [f,z.property]
  refine ⟨f,B,⟨?_,?_⟩,he⟩
  · intro z hz i
    rw [poly_empty] at hz
    simp only [axisDomain,notMem_empty,if_false]
    let x : punctured := ⟨z,hz⟩
    apply DifferentiableOn.congr (f:=fun u => F (slide x i u))
    · exact fun w hw => (hr x i w hw).differentiableWithinAt
    intro w hw
    change f (update x.val i w) = _
    rw [← slide_val hw,he]
  intro z hz
  rw [poly_empty] at hz
  simpa only [f,dif_pos hz] using hb ⟨z,hz⟩

end Septic.QuarticMotion
