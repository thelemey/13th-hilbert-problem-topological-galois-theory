import Septic.PairEstimates
import Septic.PointedStage

/-! Записка 49, §§4–7. Область определения семи точек до замены переменных. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Deformation Density InvariantForm
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {A E : IntermediateField k M}
    {x t : Label → M} {U W : Form M} {z : Row M} {a b c : M}

def DefinedPoint (A : IntermediateField k M) {V : WeierstrassCurve M}
    (P : V.toAffine.Point) : Prop :=
  abscissa P ∈ A ∧ InvariantForm.ordinate P ∈ A

theorem image_mem {Q : Quartic M} {q r s : M} (hQ : ∀ i, Q i ∈ A)
    (hq : q ∈ A) (hr : r ∈ A) (hs : s ∈ A) :
    (Pointed.image Q q r s).1 ∈ A ∧ (Pointed.image Q q r s).2 ∈ A := by
  have h₂ : (2:M) ∈ A := by norm_num
  have hu : Pointed.top Q q r s / r^2 ∈ A := A.div_mem
    (A.add_mem (A.add_mem (A.mul_mem (A.mul_mem h₂ hq) hs) (A.mul_mem (hQ 1) hr))
      (A.mul_mem h₂ (hQ 0))) (pow_mem hr 2)
  exact ⟨hu,A.div_mem (A.sub_mem (A.mul_mem (A.sub_mem (pow_mem hu 2)
    (A.mul_mem (A.mul_mem (by norm_num : (4:M) ∈ A) (hQ 4)) (hQ 0))) hr)
    (A.add_mem (A.mul_mem (hQ 1) hu) (A.mul_mem (A.mul_mem h₂ (hQ 3)) (hQ 0))))
    (A.mul_mem h₂ hq)⟩

theorem along_mem {B : Form M} (hb : ∀ i j, B i j ∈ A) (hr : a ∈ A) (hs : b ∈ A) :
    alongT B a b ∈ A := by
  have hu (i) : specialize B a i ∈ A := A.add_mem
    (A.add_mem (hb 0 i) (A.mul_mem (hb 1 i) hr)) (A.mul_mem (hb 2 i) (pow_mem hr 2))
  exact A.add_mem (hu 1) (A.mul_mem (A.mul_mem (by norm_num : (2:M) ∈ A) hs) (hu 2))

theorem RegularPencil.defined_mark [CharZero M] [IsGalois E M]
    (h : RegularPencil x t U W z) (hc : ConjugatePairs E x t)
    (hx : RootLabels a b c x) (hi : E ≤ A) (hz : ∀ i, z i ∈ A)
    (hu : ∀ m, x m ∈ A) (hv : ∀ m, t m ∈ A) (i : Fin 3) (m : Label) :
    DefinedPoint A (h.points hx i m) := by
  let B := adjoin E (Set.range z)
  have hl : B.restrictScalars k ≤ A := by
    unfold B
    rw [restrictScalars_adjoin_eq_sup]
    exact sup_le hi (adjoin_le_iff.mpr (by rintro _ ⟨j,rfl⟩; exact hz j))
  obtain ⟨Q,q,he⟩ := h.pointed_data hc
  obtain ⟨_,_,hr,_⟩ := h.descend hc
  have hQ (l) : centered U W z i l ∈ A := by
    rw [← (he i).1]
    exact hl (Q i l).property
  have hq : Diagram.ordinate U W z i ∈ A := by
    rw [← (he i).2]
    exact hl (q i).property
  exact image_mem hQ hq (A.sub_mem (hu m) (hi hr))
    (along_mem (fun j l => hl (h.matrix_over hc i j l)) (hu m) (hv m))

end Septic.Diagram
