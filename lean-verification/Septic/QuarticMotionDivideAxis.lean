import Septic.QuarticMotionAxisValue

/-! Записка 62. §9. Деление разности на координату в кольце ограниченных функций. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {s : Set (Fin 3)} {i j : Fin 3} {z : Fin 3 → ℂ} {w : ℂ}
  {f g : (Fin 3 → ℂ) → ℂ} {B : ℝ}

noncomputable def divideAxis (i : Fin 3) (f : (Fin 3 → ℂ) → ℂ) (z : Fin 3 → ℂ) :=
  (f z - axisValue i f z) / z i

theorem PolyBound.divide (h : PolyBound f B ∅) (i : Fin 3) :
    PolyBound (divideAxis i f) (B+B+1) ∅ := by
  constructor
  · intro z hz j
    have ha := ((h.value i).mono (empty_subset _)).regular z hz j
    have hc : DifferentiableOn ℂ (fun w : ℂ => update z j w i) (axisDomain ∅ j) := by
      by_cases hj : i = j
      · subst j
        simpa only [update_self] using (differentiableOn_id (𝕜:=ℂ) (s:=axisDomain ∅ i))
      simp only [update_of_ne hj]
      exact differentiableOn_const _
    exact ((h.regular _ hz j).sub ha).div hc fun w hw =>
      (show update z j w ∈ punctured by rw [← poly_empty]; exact poly_update hz hw) i |>.1
  intro z hz
  have hh : z i ∈ hole := by simpa [axisDomain] using hz i
  have he := (h.slice (poly_mono (subset_insert i ∅) hz)).quotient_bound hh
  simpa only [update_eq_self,divideAxis,axisValue] using he

end Septic.QuarticMotion
