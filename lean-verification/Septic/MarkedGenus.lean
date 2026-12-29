import Septic.OrbitGenus
import Septic.JointOrbit

/-! Записка 49, теорема 2 и предложение 3. Оценка рода для
любого поля определения отмеченных точек на слое. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Deformation Density InvariantForm
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k] [CharZero M]
    [IsAlgClosed M] {D : IntermediateField k M}
    {x t : Label → M} {U W : Form M} {z : Row M} {a b c : M}

def GenusFourteen (k : Type) [Field k] [Algebra k M] {x t : Label → M} {U W : Form M}
    {z : Row M} (h : RegularPencil x t U W z) {a b c : M} (hx : RootLabels a b c x) : Prop :=
  ∀ i l : Fin 3, i ≠ l →
    let F := pairBase k (familyJ U W z i) (familyJ U W z l)
    ∃ (p q : F) (P : Label → Points (model p) M) (Q : Label → Points (model q) M),
      IsBlock h hx i p P ∧ IsBlock h hx l q Q ∧ Generates (fourteen P Q) ∧
        let R := pointField (fourteen P Q)
        (CurveField F R ∧ 14 ≤ gapGenus F R) ∧
          ∀ K : IntermediateField F M, K.FG → R ≤ K → CurveField F K ∧ 14 ≤ gapGenus F K

set_option maxHeartbeats 650000 in
theorem Prepared.genus_fourteen (h : Prepared D x t U W z)
    (hx : RootLabels a b c x) (hm : Algebra.trdeg k M = 3)
    (ho : FullOrbits k h.regular hx) : GenusFourteen k h.regular hx := by
  intro i l hil F
  obtain ⟨p,q,P,Q,hP,hQ,hg⟩ := ho i l hil
  refine ⟨p,q,P,Q,hP,hQ,hg,?_⟩
  intro R
  letI : IsAlgClosed F := (algebraicClosure.isAlgClosure
    k⟮familyJ U W z i,familyJ U W z l⟯ M).isAlgClosed
  obtain ⟨_,hj⟩ := h.full
  obtain ⟨_,ht,hf⟩ := pair_fiber (pair_independent (hj.marked i l i hil)) hm
  obtain ⟨_,hp,hp',_⟩ := hP
  obtain ⟨_,hq,hq',_⟩ := hQ
  have he := fourteen_genus ht hf hp hp' hq hq' hg
  exact ⟨he R (pointField_fg _) le_rfl,he⟩

end Septic.Diagram
