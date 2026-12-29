import Septic.CommonFiber
import Septic.KernelPush

/-! Записка 49, §§4–7. Совместная сюръективность на циклах каждого из трёх слоёв. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Deformation Density InvariantForm
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {A E : IntermediateField k M}
    {x t : Label → M} {U W : Form M} {z : Row M} {a b c : M}

open ConstantCurve

variable {K D : IntermediateField k M} {L : IntermediateField K M}
    [IsAlgClosed M] [CharZero k] [CharZero M]

def Fills {F : IntermediateField k M} {B C : IntermediateField F M} (hl : B ≤ C)
    {p q : F} (P : Label → Points (model p) M) (Q : Label → Points (model q) M) : Prop :=
  ∃ X : Family (models (model p) (model q)) C,
    (∀ i, Point.map C.val (X i) = fourteen P Q i) ∧
    ∀ (u : Cycles F B M) (Y : Family (models (model p) (model q)) M),
      ∃ z : Cycles F C M, push hl z = u ∧ evaluate X z = Y ∧
        cycleDegree F C M z = cycleDegree F B M u

def FiberCycles (D A : IntermediateField k M) {x t : Label → M} {U W : Form M}
    {z : Row M} (h : RegularPencil x t U W z) {a b c : M} (hx : RootLabels a b c x) : Prop :=
  ∀ i l : Fin 3, i ≠ l →
    let F := pairBase k (familyJ U W z i) (familyJ U W z l)
    let B := adjoin F (D : Set M)
    let C := adjoin F (A : Set M)
    ∃ (hl : B ≤ C) (p q : F) (P : Label → Points (model p) M) (Q : Label → Points (model q) M),
      IsBlock h hx i p P ∧ IsBlock h hx l q Q ∧ Fills hl P Q

set_option maxHeartbeats 850000 in
theorem Prepared.fiber_cycles (h : Prepared D x t U W z)
    (hx : RootLabels a b c x) (hm : Algebra.trdeg k M = 3)
    (hd : Algebra.trdeg k D = 1) (hD : D.FG)
    (hs : FiberEstimates D A h.regular hx) : FiberCycles D A h.regular hx := by
  intro i l hil F B C
  obtain ⟨hb,hc,hlt,_,_,_,p,q,P,Q,hP,hQ,hg,hk⟩ := hs i l hil
  obtain ⟨X,hX⟩ := pointField_descent hk
  refine ⟨hlt.le,p,q,P,Q,hP,hQ,X,hX,?_⟩
  letI : IsAlgClosed F := (algebraicClosure.isAlgClosure
    k⟮familyJ U W z i,familyJ U W z l⟯ M).isAlgClosed
  obtain ⟨_,hj⟩ := h.full
  have hi := pair_independent (hj.marked i l i hil)
  obtain ⟨_,ht,hf⟩ := pair_fiber hi hm
  obtain ⟨hp,hp₀,hp₁,_⟩ := hP
  obtain ⟨hq,hq₀,hq₁,_⟩ := hQ
  have hr := two_blocks hi (h.relative.j i l hil) hm hd hD p q hp hq
  have hw (m) : ∃ t : F, t ≠ 0 ∧ t ≠ 1728 ∧ models (model p) (model q) m = model t := by
    rcases m with _|_
    · exact ⟨p,hp₀,hp₁,rfl⟩
    · exact ⟨q,hq₀,hq₁,rfl⟩
  exact cycles_onto ht hf hb hc hlt.le hw hr hg hX

end Septic.Diagram
