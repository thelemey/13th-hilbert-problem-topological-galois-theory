import Septic.LiftedMarked
import Septic.LabelSymmetry
import Septic.MovingSum

/-! Записка 49, §6. Подъём действия на все три размеченные
кубики с фиксацией 2-примарного кручения. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Deformation
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M] [IsAlgClosed M]
    {K E D : IntermediateField k M} {L : IntermediateField K M}
    [IsGalois K L] [IsGalois E M] {x t : Label → M} {U W : Form M} {z : Row M}
    {a b c : M}

set_option maxHeartbeats 650000 in
theorem Prepared.lifted (h : Prepared D x t U W z)
    (hx : RootLabels a b c x) (hc : ConjugatePairs E x t)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L) (hρ : PermutesSeven ρ y)
    (hy : L.val ∘ y = x) (s : FullStage L E)
    (i l n : Fin 3) [(model (familyJ U W z n)).IsElliptic]
    (C : VariableChange M) (hC : C • pointed (centered U W z n) = model (familyJ U W z n)) :
    letI := h.regular.centered_elliptic n
    Lifted (pairBase k (familyJ U W z i) (familyJ U W z l))
      (fun m => changeEquiv hC (h.regular.points hx n m)) := by
  let B := adjoin E (Set.range z)
  let B' := B.restrictScalars k
  letI := h.regular.centered_elliptic n
  obtain ⟨π,_⟩ := stage_action ρ y hρ s.tower.le s.inter
  have sb := s.label_stage π h.regular hc
  obtain ⟨Q,_,hQ,he⟩ := h.regular.pointed_models hc hx
  let S : WeierstrassCurve B' := pointed (Q n)
  letI : S.IsElliptic := hQ n
  have hj (m) : algebraMap B M (pointed (Q m)).j = familyJ U W z m :=
    (he m).2.2.2.2.2
  have hm (m) : familyJ U W z m ∈ B' := by
    rw [← hj]
    exact (pointed (Q m)).j.property
  have hs : algebraMap B' M S.j = familyJ U W z n := hj n
  obtain ⟨_,hJ⟩ := h.full
  have ht := hJ.independent.transcendental n
  have h₀ : S.j ≠ 0 := by
    intro hz
    apply ht
    rw [← hs,hz,map_zero]
    exact isAlgebraic_zero
  have h₁ : S.j ≠ 1728 := by
    intro hz
    apply ht
    rw [← hs,hz,map_ofNat]
    exact isAlgebraic_nat _
  have hv : (model S.j).baseChange M = model (familyJ U W z n) := by
    rw [base_model,hs]
  refine lifted_marked h₀ h₁ (he n).2.2.2.2.1 hv hC
    (markedSeven U W z n x t) (h.regular.marked hx n).2.2.2.1 ?_ (algebraicClosure.algebraicClosure_eq_bot _ _)
  intro g
  have hl : E ≤ B' := fun r hr => B.algebraMap_mem (⟨r,hr⟩ : E)
  obtain ⟨σ,hσ,hτ,hfix⟩ := sb.lift_pairs_torsion hl hc ρ y hρ hy hx.inj S rfl rfl g
  exact ⟨σ,h.regular.map_marked hc n σ hσ hτ,pair_constants_map (hm i) (hm l) σ,hfix⟩

end Septic.Diagram
