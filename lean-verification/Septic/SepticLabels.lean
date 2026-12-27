import Septic.LabelStage

/-! Записка 47, теорема 1. Одно разрешимое расширение степени
не больше шести размечает все три диаграммы и сохраняет A₇. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

def LabelsOver {K : IntermediateField k Ω} (L : IntermediateField K Ω)
    (E : IntermediateField k Ω) (x t : Label → Ω) : Prop :=
  ∀ (U W : Form Ω) (z : Row Ω), RegularPencil x t U W z →
    let B := adjoin E (Set.range z)
    (∀ i j, U i j ∈ E) ∧ (∀ i j, W i j ∈ E) ∧ residualX U W ∈ E ∧ residualY U W ∈ E ∧
    FiniteDimensional E B ∧ IsGalois E B ∧ Module.finrank E B ≤ 6 ∧ IsSolvable (B ≃ₐ[E] B) ∧
    Tower E (B.restrictScalars k) ∧ FullStage L (B.restrictScalars k) ∧
    (∀ i, let C := basePresentation (member U W (z i))
          C.Over B ∧ C.Through x t) ∧
    ∀ C : Presentation Ω, C.Through x t →
      ∃! i, C.SameTarget (basePresentation (member U W (z i)))

omit [CharZero k] [IsAlgClosed k] in
theorem labels_over {K E : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] [IsGalois E Ω] {t : Label → Ω} (s : FullStage L E)
    (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (hc : ConjugatePairs E x t) :
    LabelsOver L E x t := by
  intro U W z h B
  obtain ⟨hl,hr,hx,hy⟩ := h.descend hc
  obtain ⟨hd,hg,hn,hs⟩ := h.label_order hc
  refine ⟨hl,hr,hx,hy,hd,hg,hn,hs,(h.over_base hc).tower h.distinct,
    s.label_stage π h hc,fun i => ⟨h.over_labels hc i,(h.diagram i).base_through⟩,?_⟩
  intro C he
  have ht (i) : C.SameTarget (basePresentation (member U W (z i))) ↔
      Scaled C.matrix (member U W (z i)) := by
    rw [Presentation.target_iff (h.diagram i).base_through,(h.diagram i).base_matrix]
  simp_rw [ht]
  exact h.complete he.nonzero C.determinant_zero he.points

set_option maxHeartbeats 600000 in
theorem septic_labels (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    SolvableByTower K L ↔ ∃ E : IntermediateField k Ω, FullStage L E ∧
      ∃ (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (t : Label → stageField L E),
        PermutesSeven π (stageValue L E ∘ labelIn K x) ∧ PermutesSeven π t ∧
        Function.Injective t ∧ crossRank k t = 1 ∧ ThreeDiagrams k x ((stageField L E).val ∘ t) ∧
        LabelsOver L E x ((stageField L E).val ∘ t) := by
  intro K L
  refine Iff.trans (septic_three_diagrams hi hx ht) ?_
  constructor
  · rintro ⟨E,s,π,t,hπ,hp,hin,hr,ha⟩
    refine ⟨E,s,π,t,hπ,hp,hin,hr,ha,?_⟩
    obtain ⟨_,hg,_⟩ := septic_group hi hx ht
    haveI := stage_galois L s.tower.le
    haveI := oriented_stage_galois (x := x) hi ht s.tower.le
    exact labels_over s π (conjugate_pairs π hπ hp)
  · rintro ⟨E,s,π,t,hπ,hp,hin,hr,ha,_⟩
    exact ⟨E,s,π,t,hπ,hp,hin,hr,ha⟩

end Septic
