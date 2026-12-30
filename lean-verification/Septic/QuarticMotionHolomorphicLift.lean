import Septic.QuarticMotionSliceSlide
import Septic.QuarticMotionPowerLift

/-! Записка 62. §9. Голоморфность вдоль листа из локальных голоморфных выражений над базой. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function Topology
open scoped Classical
variable {Y : Type} [TopologicalSpace Y] {p : Y → punctured}
  {m : ℕ} {hm : 0 < m} {i : Fin 3} {z : punctured} {w : ℂ}

def LocalExpression (p : Y → punctured) (F : Y → ℂ) : Prop :=
  ∀ y, ∃ f : (Fin 3 → ℂ) → ℂ, DifferentiableAt ℂ f (p y).val ∧
    ∀ᶠ u in 𝓝 y, F u = f (p u).val

theorem LocalExpression.along {F : Y → ℂ} (h : LocalExpression p F)
    (s : Sheets p (diskPower hm)) (hw : w ∈ hole) :
    DifferentiableAt ℂ (fun u => F (s.val (slide z i u))) w := by
  let t : ℂ → Y := fun u => s.val (slide z i u)
  have he (u : ℂ) : p (t u) = diskPower hm (slide z i u) := congrFun s.property _
  have ht : ContinuousAt t w := s.val.continuous.continuousAt.comp (slide_continuous hw)
  obtain ⟨f,hf,hu⟩ := h (t w)
  rw [he] at hf
  have hd := hf.comp w (power_slide_differentiable (z:=z) (i:=i) hm hw)
  apply hd.congr_of_eventuallyEq
  filter_upwards [ht.eventually hu] with u hu'
  change F (t u) = f (diskPower hm (slide z i u)).val
  rw [hu',he]

theorem LocalExpression.pull {F : Y → ℂ} (h : LocalExpression p F)
    (s : Sheets p (diskPower hm)) (hb : ∃ B, ∀ y, ‖F y‖ ≤ B) :
    HasRepresentative (fun z => F (s.val z)) := by
  obtain ⟨B,hB⟩ := hb
  exact has_of_slides _ B (fun z => hB _) (fun z i w hw => h.along s hw)

end Septic.QuarticMotion
