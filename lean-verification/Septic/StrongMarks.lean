import Septic.PreparedLift
import Septic.IndependentMarks
import Septic.SeparateModels

/-! Записка 49, §§5–7. Усиление независимости без теории
комплексного умножения. Для каждого из двух модулей указываются
сам параметр над полем пары и отождествление короткой модели. -/
namespace Septic.Deformation
open Quarter WeierstrassCurve Affine IntermediateField Cubic Twist
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k] [CharZero M]
    [IsAlgClosed M] {F : IntermediateField k M} {j : M} {V : WeierstrassCurve M}

theorem to_strong (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (ht : Transcendental k j) {P : Label → V.toAffine.Point}
    (hl : Lifted F P) (hv : ∃ i, Moves F (P i-P 0)) (hi : Independent F P) :
    Strong F j P := by
  intro p he hV
  subst V
  have hp : p ≠ 0 := by
    intro hz
    apply ht
    rw [← he,hz,map_zero]
    exact isAlgebraic_zero
  have hp' : p ≠ 1728 := by
    intro hz
    apply ht
    rw [← he,hz,map_ofNat]
    exact isAlgebraic_nat _
  apply strong_relations hd hf hp hp' hl _ hv
  by_contra hn
  exact one_ne_zero (hi (fun _ => 1) (by simpa using hn) 0)

end Septic.Deformation

namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Deformation
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k] [CharZero M]
    [IsAlgClosed M] {K E D : IntermediateField k M} {L : IntermediateField K M}
    [IsGalois K L] [IsGalois E M] {x t : Label → M} {U W : Form M} {z : Row M}
    {a b c : M}

def StrongMarks (k : Type) [Field k] [Algebra k M] {x t : Label → M} {U W : Form M}
    {z : Row M} (h : RegularPencil x t U W z) {a b c : M} (hx : RootLabels a b c x) : Prop :=
  ∀ i l n : Fin 3, i ≠ l → (n = i ∨ n = l) →
    let F := pairBase k (familyJ U W z i) (familyJ U W z l)
    let Q := centered U W z n
    let V := model (familyJ U W z n)
    letI := h.centered_elliptic n
    ∃ _ : V.IsElliptic, (∃ C : VariableChange M, C • pointed Q = V) ∧
      ∀ (C : VariableChange M) (hc : C • pointed Q = V),
        let P := fun m => changeEquiv hc (h.points hx n m)
        (∃ p : F, (p:M) = familyJ U W z n ∧ V = (model p).baseChange M) ∧
          Strong F (familyJ U W z n) P

set_option maxHeartbeats 850000 in
theorem Prepared.strong_marks (h : Prepared D x t U W z)
    (hx : RootLabels a b c x) (hm : Algebra.trdeg k M = 3)
    (hc : ConjugatePairs E x t)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L) (hρ : PermutesSeven ρ y)
    (hy : L.val ∘ y = x) (s : FullStage L E)
    (hind : IndependentMarks k h.regular hx) : StrongMarks k h.regular hx := by
  intro i l n hil hn F Q V
  letI := h.regular.centered_elliptic n
  obtain ⟨hV,he,hu⟩ := hind i l n hil hn
  letI : (model (familyJ U W z n)).IsElliptic := hV
  refine ⟨hV,he,?_⟩
  intro C hC P
  obtain ⟨hd,hi⟩ := hu C hC
  obtain ⟨_,hj⟩ := h.full
  obtain ⟨_,hF,hf⟩ := pair_fiber (pair_independent (hj.marked i l i hil)) hm
  let j := familyJ U W z n
  have hjF : j ∈ F := by
    let A := k⟮familyJ U W z i,familyJ U W z l⟯
    have hh : j ∈ A := subset_adjoin k _ (by rcases hn with rfl | rfl <;> simp [j])
    exact (algebraicClosure A M).algebraMap_mem (⟨j,hh⟩ : A)
  refine ⟨⟨⟨j,hjF⟩,rfl,by rw [base_model]; rfl⟩,?_⟩
  exact to_strong hF hf (hj.independent.transcendental n)
    (h.lifted hx hc ρ y hρ hy s i l n C hC) hd hi

end Septic.Diagram
