import Septic.GeometricPair

/-! Записка 49, §§4–7. Общая подготовка для трёх геометрических слоёв. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Deformation Density InvariantForm
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {A E : IntermediateField k M}
    {x t : Label → M} {U W : Form M} {z : Row M} {a b c : M}

variable {K D : IntermediateField k M} {L : IntermediateField K M}
    [IsGalois K L] [IsGalois E M] [IsAlgClosed M] [CharZero M]

def CommonFiber {K : IntermediateField k M} (L : IntermediateField K M)
    (E D : IntermediateField k M) {x t : Label → M} {U W : Form M} {z : Row M}
    (h : RegularPencil x t U W z) {a b c : M} (hx : RootLabels a b c x) : Prop :=
  ∃ R : IntermediateField E M, FullStage L (R.restrictScalars k) ∧
    FiniteDimensional E R ∧ Module.finrank E R ≤ 48 ∧
    (∀ i, z i ∈ R) ∧ (∀ i, familyJ U W z i ∈ R) ∧
    let A := (stageField L (R.restrictScalars k)).restrictScalars k
    D ≤ A ∧ A.FG ∧ DefinedBlocks A h hx ∧ FiberEstimates D A h hx

set_option maxHeartbeats 850000 in
theorem Prepared.common_fiber (h : Prepared D x t U W z)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L) (hρ : PermutesSeven ρ y)
    (s : FullStage L E) (hx : RootLabels a b c x)
    (hc : ConjugatePairs E x t) (hk : K.FG)
    (hu : ∀ i, x i ∈ stageField L E) (ht : ∀ i, t i ∈ stageField L E)
    (hd : D ≤ (stageField L E).restrictScalars k)
    (hs : BaseEstimates D h.regular hx) : CommonFiber L E D h.regular hx := by
  obtain ⟨_,hj⟩ := h.full
  obtain ⟨R,hR,hf,hb,hz,hm,he⟩ := h.regular.common_base ρ y hρ s hx hc hj.independent hu ht
  let A := (stageField L (R.restrictScalars k)).restrictScalars k
  have hr : E ≤ R.restrictScalars k := fun u hu => R.algebraMap_mem (⟨u,hu⟩ : E)
  have hl : D ≤ A := hd.trans (Curve.stage_mono hr)
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite K L
  have ha : A.FG := by
    unfold A
    rw [stageField_eq]
    exact fg_sup (hR.tower.fg hk) (fg_extension L hk)
  exact ⟨R,hR,hf,hb,hz,hm,hl,ha,he,hs.fiber hl ha he⟩

end Septic.Diagram
