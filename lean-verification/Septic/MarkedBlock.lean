import Septic.StrongMarks
import Septic.FourteenOrbits
import Septic.SeparateClasses

/-! Записка 49, §7. Отмеченные точки над полем пары
независимы над кольцом эндоморфизмов классов. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Deformation Density
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k] [CharZero M]
    [IsAlgClosed M] {K E D : IntermediateField k M} {L : IntermediateField K M}
    [IsGalois K L] [IsGalois E M] {x t : Label → M} {U W : Form M} {z : Row M}
    {a b c : M}

def IsBlock {x t : Label → M} {U W : Form M}
    {z : Row M} (h : RegularPencil x t U W z) {a b c : M} (hx : RootLabels a b c x)
    (n : Fin 3) {F : IntermediateField k M} (p : F) (P : Label → Points (model p) M) : Prop :=
  (p:M) = familyJ U W z n ∧ p ≠ 0 ∧ p ≠ 1728 ∧ ClassIndependent P ∧
  letI := h.centered_elliptic n
  ∃ (_ : ((model p).baseChange M).IsElliptic) (C : VariableChange M)
    (hC : C • pointed (centered U W z n) = (model p).baseChange M),
    P = fun m => changeEquiv hC (h.points hx n m)

theorem block_change {F : IntermediateField k M} (h : RegularPencil x t U W z)
    (hx : RootLabels a b c x) (n : Fin 3) (p : F)
    (hp : (p:M) = familyJ U W z n) (ht : Transcendental k (familyJ U W z n))
    (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (V : WeierstrassCurve M) [V.IsElliptic] (he : V = (model p).baseChange M)
    (C : VariableChange M) (hC : C • pointed (centered U W z n) = V) :
    letI := h.centered_elliptic n
    let P := fun m => changeEquiv hC (h.points hx n m)
    Lifted F P → (∃ i, Cubic.Moves F (P i-P 0)) → Cubic.Independent F P →
    ∃ Q, IsBlock h hx n p Q := by
  subst V
  letI := h.centered_elliptic n
  intro P hl hv hi
  have ha : p ≠ 0 := by
    intro hz
    apply ht
    rw [← hp,hz]
    exact isAlgebraic_zero
  have hb : p ≠ 1728 := by
    intro hz
    apply ht
    rw [← hp,hz]
    exact isAlgebraic_nat _
  exact ⟨P,hp,ha,hb,class_relations hd hf ha hb hl hi hv,inferInstance,C,hC,rfl⟩

set_option maxHeartbeats 850000 in
theorem Prepared.block (h : Prepared D x t U W z)
    (hx : RootLabels a b c x) (hm : Algebra.trdeg k M = 3)
    (hc : ConjugatePairs E x t)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L) (hρ : PermutesSeven ρ y)
    (hy : L.val ∘ y = x) (s : FullStage L E)
    (hind : IndependentMarks k h.regular hx) (i l n : Fin 3)
    (hil : i ≠ l) (hn : n = i ∨ n = l) :
    let F := pairBase k (familyJ U W z i) (familyJ U W z l)
    ∃ (p : F) (P : Label → Points (model p) M), IsBlock h.regular hx n p P := by
  intro F
  letI := h.regular.centered_elliptic n
  obtain ⟨hV,⟨C,hC⟩,hu⟩ := hind i l n hil hn
  letI : (model (familyJ U W z n)).IsElliptic := hV
  obtain ⟨hd,hi⟩ := hu C hC
  obtain ⟨_,hj⟩ := h.full
  obtain ⟨_,hF,hf⟩ := pair_fiber (pair_independent (hj.marked i l i hil)) hm
  let j := familyJ U W z n
  have hjF : j ∈ F := by
    let A := k⟮familyJ U W z i,familyJ U W z l⟯
    have hh : j ∈ A := subset_adjoin k _ (by rcases hn with rfl | rfl <;> simp [j])
    exact (algebraicClosure A M).algebraMap_mem (⟨j,hh⟩ : A)
  let p : F := ⟨j,hjF⟩
  refine ⟨p,block_change h.regular hx n p rfl (hj.independent.transcendental n)
    hF hf (model j) (by rw [base_model]; rfl) C hC ?_ hd hi⟩
  exact h.lifted hx hc ρ y hρ hy s i l n C hC

end Septic.Diagram
