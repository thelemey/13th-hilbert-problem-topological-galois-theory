import Septic.MarkedGenus
import Septic.DoubleGenus
import Septic.RelativeGenus

/-! Записка 49, §7. Обе оценки для каждой пары над полем констант слоя. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Deformation Density InvariantForm
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k] [CharZero M]
    [IsAlgClosed M] {D : IntermediateField k M}
    {x t : Label → M} {U W : Form M} {z : Row M} {a b c : M}

def PairEstimates (D : IntermediateField k M) {x t : Label → M} {U W : Form M}
    {z : Row M} (h : RegularPencil x t U W z) {a b c : M} (hx : RootLabels a b c x) : Prop :=
  ∀ i l : Fin 3, i ≠ l →
    let F := pairBase k (familyJ U W z i) (familyJ U W z l)
    ∃ (p q : F) (P : Label → Points (model p) M) (Q : Label → Points (model q) M),
      IsBlock h hx i p P ∧ IsBlock h hx l q Q ∧ Generates (fourteen P Q) ∧
        let A := adjoin F (D : Set M)
        let R := pointField (fourteen P Q) ⊔ A
        R.FG ∧ CurveField F A ∧
          ∀ K : IntermediateField F M, K.FG → R ≤ K → CurveField F K ∧ A < K ∧
            14 + gapGenus F A ≤ gapGenus F K ∧ 2 * gapGenus F A ≤ gapGenus F K + 1

omit [IsAlgClosed M] [CharZero M] in
theorem proper_curve_bound {F : Type} [Field F] [Algebra F M] [CharZero F] [IsAlgClosed F]
    {A K : IntermediateField F M} (hA : CurveField F A) (hK : CurveField F K)
    (hlt : A < K) : 2 * gapGenus F A ≤ gapGenus F K + 1 := by
  apply hA.strict_bound hK (inclusion hlt.le)
  intro hs
  apply hlt.not_ge
  intro t ht
  obtain ⟨y,hy⟩ := hs ⟨t,ht⟩
  have he : (y:M) = t := congrArg Subtype.val hy
  exact he ▸ y.property

set_option maxHeartbeats 650000 in
theorem Prepared.pair_estimates [IsAlgClosed k] (h : Prepared D x t U W z)
    (hx : RootLabels a b c x) (hm : Algebra.trdeg k M = 3)
    (hd : Algebra.trdeg k D = 1) (hD : D.FG)
    (ho : FullOrbits k h.regular hx) : PairEstimates D h.regular hx := by
  intro i l hil F
  obtain ⟨p,q,P,Q,hP,hQ,hg⟩ := ho i l hil
  refine ⟨p,q,P,Q,hP,hQ,hg,?_⟩
  intro A R
  letI : IsAlgClosed F := (algebraicClosure.isAlgClosure
    k⟮familyJ U W z i,familyJ U W z l⟯ M).isAlgClosed
  obtain ⟨_,hj⟩ := h.full
  have hi := pair_independent (hj.marked i l i hil)
  obtain ⟨hp₀,hp,hp',_⟩ := hP
  obtain ⟨hq₀,hq,hq',_⟩ := hQ
  have hr : R.FG := fg_sup (pointField_fg _) (ConstantCurve.join_fg F hD)
  have he := ConstantCurve.relative_genus hi (h.relative.j i l hil) hm hd hD
    p q hp₀ hq₀ hp hp' hq hq' P Q hg
  refine ⟨hr,(he R hr le_sup_left le_sup_right).2.1,?_⟩
  intro K hK hl
  obtain ⟨hk,ha,hh,hg'⟩ := he K hK (le_sup_left.trans hl) (le_sup_right.trans hl)
  exact ⟨hk,hh,hg',proper_curve_bound ha hk hh⟩

end Septic.Diagram
