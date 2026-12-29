import Septic.AxisOrbit
import Septic.PreparedPermutation

/-! Записка 49, §6. Различность всех семи абсцисс в отмеченной
модели и исключение малых степеней над полем разметки. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {B E : IntermediateField k M}
    {x t : Label → M} {U W : Form M} {z : Row M} {Q : Quartic M}

theorem pointed_over (h : ∀ i, Q i ∈ B) :
    (pointed Q).a₂ ∈ B ∧ (pointed Q).a₄ ∈ B ∧ (pointed Q).a₆ ∈ B := by
  let R (i) : B := ⟨_,h i⟩
  have he : (pointed R).baseChange M = pointed Q := pointed_map _ _
  rw [← he]
  exact ⟨(pointed R).a₂.property,(pointed R).a₄.property,(pointed R).a₆.property⟩

variable [CharZero M] [IsAlgClosed M] {K : IntermediateField k M}
    {L : IntermediateField K M} [IsGalois K L] [IsGalois E M] {a b c : M}

theorem RegularPencil.marked_orbit (h : RegularPencil x t U W z)
    (hx : RootLabels a b c x) (hc : ConjugatePairs E x t)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L) (hρ : PermutesSeven ρ y)
    (hy : L.val ∘ y = x) (s : FullStage L E) (n : Fin 3) :
    let B := (adjoin E (Set.range z)).restrictScalars k
    (∀ i, centered U W z n i ∈ B) ∧ ordinate U W z n ∈ B ∧
      Cubic.Orbit B (fun m => (markedSeven U W z n x t m).1) := by
  intro B
  obtain ⟨Q,q,he⟩ := h.pointed_data hc
  refine ⟨fun i => ?_,?_,?_⟩
  · rw [← (he n).1]
    exact (Q n i).property
  · rw [← (he n).2]
    exact (q n).property
  · obtain ⟨π,_⟩ := stage_action ρ y hρ s.tower.le s.inter
    have sb := s.label_stage π h hc
    obtain ⟨hp,hi⟩ := (h.marked hx n).2.2.2
    refine Cubic.orbit_of_points hp hi (fun g => ?_)
    have hl : E ≤ B := fun r hr => (adjoin E (Set.range z)).algebraMap_mem (⟨r,hr⟩ : E)
    obtain ⟨σ,hσ,hτ⟩ := sb.lift_pairs hl hc ρ y hρ hy hx.inj g
    exact ⟨σ,fun i => congrArg Prod.fst (h.map_marked hc n σ hσ hτ i)⟩

end Septic.Diagram
