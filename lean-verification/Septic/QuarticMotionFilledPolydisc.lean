import Septic.QuarticMotionFillAxis

/-! Записка 62. §9. Продолжение на весь полидиск с общей оценкой. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {s : Set (Fin 3)} {i j : Fin 3} {z : Fin 3 → ℂ} {w : ℂ}
  {f g : (Fin 3 → ℂ) → ℂ} {B : ℝ}

theorem PolyBound.extend (h : PolyBound f B ∅) (s : Set (Fin 3)) :
    ∃ g, PolyBound g B s ∧ EqOn g f punctured := by
  induction s, Set.toFinite s using Set.Finite.induction_on with
  | empty => exact ⟨f,h,fun _ _ => rfl⟩
  | @insert i t hi _ ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨fillAxis i g,hg.fill i,EqOn.trans ((fillAxis_agrees hi).mono ?_) he⟩
    rw [← poly_empty]
    exact poly_mono (empty_subset _)

theorem fill_polydisc (h : PolyBound f B ∅) :
    ∃ g, EqOn g f punctured ∧ ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ < 1) →
      ‖g z‖ ≤ B ∧ ∀ i, DifferentiableOn ℂ (fun w => g (update z i w)) (ball 0 1) := by
  obtain ⟨g,hg,he⟩ := h.extend univ
  refine ⟨g,he,fun z hz => ?_⟩
  have hh : z ∈ polyDomain univ := by
    intro i
    simpa [axisDomain,mem_ball] using hz i
  exact ⟨hg.bounded _ hh,fun i => by simpa [axisDomain] using hg.regular z hh i⟩

end Septic.QuarticMotion
