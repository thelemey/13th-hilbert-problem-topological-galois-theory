import Septic.DefinedChange
import Septic.CurveStage

/-! Записка 49, §§4–7. Все блоки определены после одной подготовки степени не выше 48. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Deformation Density InvariantForm
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {A E : IntermediateField k M}
    {x t : Label → M} {U W : Form M} {z : Row M} {a b c : M}

def DefinedBlocks [CharZero M] (A : IntermediateField k M) {x t : Label → M} {U W : Form M}
    {z : Row M} (h : RegularPencil x t U W z) {a b c : M} (hx : RootLabels a b c x) : Prop :=
  ∀ (i : Fin 3) (F : IntermediateField k M) (p : F) (P : Label → Points (model p) M),
    IsBlock h hx i p P → ∀ m, DefinedPoint A (P m)

variable {K : IntermediateField k M} {L : IntermediateField K M}
    [IsGalois K L] [IsGalois E M] [IsAlgClosed M] [CharZero M]

set_option maxHeartbeats 850000 in
theorem RegularPencil.common_base (h : RegularPencil x t U W z)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L) (hρ : PermutesSeven ρ y)
    (s : FullStage L E) (hx : RootLabels a b c x)
    (hc : ConjugatePairs E x t) (hj : AlgebraicIndependent k (familyJ U W z))
    (hu : ∀ i, x i ∈ stageField L E) (ht : ∀ i, t i ∈ stageField L E) :
    ∃ R : IntermediateField E M, FullStage L (R.restrictScalars k) ∧
      FiniteDimensional E R ∧ Module.finrank E R ≤ 48 ∧
      (∀ i, z i ∈ R) ∧ (∀ i, familyJ U W z i ∈ R) ∧
      DefinedBlocks ((stageField L (R.restrictScalars k)).restrictScalars k) h hx := by
  let B := adjoin E (Set.range z)
  obtain ⟨_,_,_,Q,_,hQ,T,hT,hf,_,hd,he⟩ := s.pointed_stage ρ y hρ hx h hc hj
  let R := T.restrictScalars E
  let A := (stageField L (R.restrictScalars k)).restrictScalars k
  have hb : ∀ b ∈ B, b ∈ R := fun b h => T.algebraMap_mem (⟨b,h⟩ : B)
  have hz (i) : z i ∈ R := hb _ (subset_adjoin E _ (Set.mem_range_self i))
  have hr (i) : familyJ U W z i ∈ R := by
    rw [← (he i).2.2.2.2.2.1]
    exact hb _ (pointed (Q i)).j.property
  have h₀ : E ≤ R.restrictScalars k := fun u hu => R.algebraMap_mem (⟨u,hu⟩ : E)
  have h₁ : R.restrictScalars k ≤ A := by unfold A;rw [stageField_eq];exact le_sup_left
  have h₂ : (stageField L E).restrictScalars k ≤ A := Curve.stage_mono h₀
  refine ⟨R,hT,hf,hd,hz,hr,?_⟩
  intro i F p P hP
  obtain ⟨_,_,_,_,hw,hj',hC⟩ := he i
  exact hP.defined hw hj' hC (fun _ hu => h₁ hu)
    (h.defined_mark hc hx (h₀.trans h₁) (fun i => h₁ (hz i))
      (fun i => h₂ (hu i)) (fun i => h₂ (ht i)) i)

end Septic.Diagram
