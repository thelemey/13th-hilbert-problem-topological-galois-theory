import Septic.QuarticMotionUniformSlice
import Septic.QuarticMotionLogTube

/-! Записка 62. §9. Области с частично заполненными координатными гиперплоскостями. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {s : Set (Fin 3)} {i j : Fin 3} {z : Fin 3 → ℂ} {w : ℂ}
  {f g : (Fin 3 → ℂ) → ℂ} {B : ℝ}

noncomputable def axisDomain (s : Set (Fin 3)) (i : Fin 3) : Set ℂ :=
  if i ∈ s then ball 0 1 else hole

def polyDomain (s : Set (Fin 3)) : Set (Fin 3 → ℂ) :=
  {z | ∀ i, z i ∈ axisDomain s i}

theorem poly_empty : polyDomain ∅ = punctured := by
  ext z
  simp [polyDomain,axisDomain,mem_hole,punctured,and_comm]

theorem axis_open : IsOpen (axisDomain s i) := by
  unfold axisDomain
  split
  · exact isOpen_ball
  · exact hole_open

theorem axis_mono {t : Set (Fin 3)} (h : s ⊆ t) : axisDomain s i ⊆ axisDomain t i := by
  by_cases hi : i ∈ s
  · simp [axisDomain,hi,h hi]
  by_cases ht : i ∈ t
  · simp only [axisDomain,hi,ht,if_true,if_false]
    exact fun _ hx => hx.1
  simp [axisDomain,hi,ht]

theorem poly_update (hz : z ∈ polyDomain s) (hw : w ∈ axisDomain s i) :
    update z i w ∈ polyDomain s := by
  intro j
  by_cases e : j = i
  · subst j
    simpa using hw
  rw [update_of_ne e]
  exact hz j

theorem poly_drop (hz : z ∈ polyDomain (insert i s)) (hw : w ∈ hole) :
    update z i w ∈ polyDomain s := by
  intro j
  by_cases e : j = i
  · subst j
    rw [update_self]
    exact axis_mono (empty_subset s) (by simpa [axisDomain] using hw)
  rw [update_of_ne e]
  simpa [axisDomain,e] using hz j

structure PolyBound (f : (Fin 3 → ℂ) → ℂ) (B : ℝ) (s : Set (Fin 3)) : Prop where
  regular : ∀ z ∈ polyDomain s, ∀ i, DifferentiableOn ℂ (fun w => f (update z i w))
    (axisDomain s i)
  bounded : ∀ z ∈ polyDomain s, ‖f z‖ ≤ B

theorem PolyBound.slice (h : PolyBound f B s) (hz : z ∈ polyDomain (insert i s)) :
    BoundedSlice (fun w => f (update z i w)) B := by
  obtain ⟨a,ha⟩ := Filter.nonempty_of_mem near_hole
  constructor
  · have hr := h.regular _ (poly_drop hz ha) i
    have hh : hole ⊆ axisDomain s i := by
      simpa [axisDomain] using axis_mono (i:=i) (empty_subset s)
    simpa [update_idem] using hr.mono hh
  exact fun _ hw => h.bounded _ (poly_drop hz hw)

end Septic.QuarticMotion
