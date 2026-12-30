import Septic.QuarticMotionAxisValue

/-! Записка 62. §9. Продолжение через одну из трёх координатных плоскостей. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {s : Set (Fin 3)} {i j : Fin 3} {z : Fin 3 → ℂ} {w : ℂ}
  {f g : (Fin 3 → ℂ) → ℂ} {B : ℝ}

noncomputable def fillAxis (i : Fin 3) (f : (Fin 3 → ℂ) → ℂ) (z : Fin 3 → ℂ) :=
  fillZero (fun w => f (update z i w)) (z i)

theorem fillAxis_agrees (hi : i ∉ s) : EqOn (fillAxis i f) f (polyDomain s) := by
  intro z hz
  have hh : z i ∈ hole := by simpa [axisDomain,hi] using hz i
  simp [fillAxis,fill_agrees hh]

theorem PolyBound.fill (h : PolyBound f B s) (i : Fin 3) :
    PolyBound (fillAxis i f) B (insert i s) := by
  constructor
  · intro z hz j
    by_cases hj : j = i
    · subst j
      simpa only [fillAxis,update_idem,update_self,axisDomain,mem_insert_iff,
        true_or,if_true] using (h.slice hz).fills
    by_cases he : z i = 0
    · simpa only [fillAxis,update_of_ne (Ne.symm hj),he,axisValue] using
        (h.value i).regular _ hz j
    have hh : z i ∈ hole :=
      ⟨by simpa [axisDomain] using hz i,he⟩
    have hh' : z ∈ polyDomain s := by simpa using poly_drop hz hh
    rw [axis_other hj]
    apply (h.regular z hh' j).congr
    intro w _
    unfold fillAxis
    rw [update_of_ne (Ne.symm hj),fill_agrees hh]
    change f (update (update z j w) i (z i)) = _
    rw [update_comm hj,update_eq_self]
  intro z hz
  exact (h.slice hz).bound (by simpa [axisDomain] using hz i)

end Septic.QuarticMotion
