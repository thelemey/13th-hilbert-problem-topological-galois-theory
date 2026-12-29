import Septic.SecondAxis
import Septic.FirstAxis

/-! Записка 49, §6. Обе проекции в одной и той же отмеченной
модели пучка. Никаких дополнительных гипотез общего положения. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M] [IsAlgClosed M]
    {K E : IntermediateField k M} {L : IntermediateField K M}
    [IsGalois K L] [IsGalois E M] {x t : Label → M} {U W : Form M} {z : Row M}
    {a b c : M}

omit [CharZero M] in
theorem RegularPencil.t_outside (h : RegularPencil x t U W z)
    (hx : RootLabels a b c x) (hc : ConjugatePairs E x t)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L) (hρ : PermutesSeven ρ y)
    (hy : L.val ∘ y = x) (s : FullStage L E) (i : Label) : t i ≠ residualY U W := by
  intro he
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨g,hg⟩ := moveLabel i j
  obtain ⟨σ,_,hσ⟩ := s.lift_pairs le_rfl hc ρ y hρ hy hx.inj g
  have hm : t i ∈ E := he.symm ▸ (h.descend hc).2.2.2
  have hu : t j = t i := by
    rw [← hg,← hσ]
    exact σ.commutes (⟨_,hm⟩ : E)
  exact h.values 0 j i hj (by rw [hu]; simp [separatesPair])

theorem RegularPencil.both_axes (h : RegularPencil x t U W z)
    (hx : RootLabels a b c x) (hc : ConjugatePairs E x t)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L) (hρ : PermutesSeven ρ y)
    (hy : L.val ∘ y = x) (s : FullStage L E) (n : Fin 3) :
    Cubic.Shifted (h.points hx n) x ∧ Cubic.Shifted (h.points hx n) t := by
  let B := adjoin E (Set.range z)
  obtain ⟨hQ,_,ho⟩ := h.marked_orbit hx hc ρ y hρ hy s n
  obtain ⟨_,_,hr,hs⟩ := h.descend hc
  exact ⟨h.first_axis hx n ho hQ,h.second_axis hx n ho hQ
    (B.algebraMap_mem (⟨_,hr⟩ : E)) (B.algebraMap_mem (⟨_,hs⟩ : E))
    (h.matrix_over hc n) (h.t_outside hx hc ρ y hρ hy s)⟩

end Septic.Diagram
