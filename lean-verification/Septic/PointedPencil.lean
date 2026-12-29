import Septic.PointedOrigin
import Septic.RegularPencil
import Septic.DiagramCover

/-! Записка 49, §4. Для каждой из трёх диаграмм отмечаем нуль и
семь попарно различных конечных точек. В этой части не требуется
общего положения прообразов относительно второй проекции. -/
namespace Septic.Diagram
open WeierstrassCurve Pointed
open scoped WeierstrassCurve.Projective
variable {M : Type} [Field M] [CharZero M] {a b c : M}
    {x t : Label → M} {U W : Form M} {z : Row M}

def centered (U W : Form M) (z : Row M) (i : Fin 3) :=
  shiftQ (familyQ U W z i) (residualX U W)

def ordinate (U W : Form M) (z : Row M) (i : Fin 3) :=
  alongT (member U W (z i)) (residualX U W) (residualY U W)

def markedPair (U W : Form M) (z : Row M) (i : Fin 3) (r s : M) :=
  (r - residualX U W,alongT (member U W (z i)) r s)

def markedSeven (U W : Form M) (z : Row M) (i : Fin 3) (x t : Label → M) (m : Label) :=
  let p := markedPair U W z i (x m) (t m)
  Pointed.image (centered U W z i) (ordinate U W z i) p.1 p.2

omit [CharZero M] in
theorem RegularPencil.origin_data (h : RegularPencil x t U W z)
    (hx : RootLabels a b c x) (i : Fin 3) :
    ordinate U W z i ^ 2 = centered U W z i 0 ∧ ordinate U W z i ≠ 0 := by
  obtain ⟨hl,hr⟩ := residual_pair hx h.left h.right h.resultant h.minor
  have he : ordinate U W z i ^ 2 = quarticAt (familyQ U W z i) (residualX U W) := by
    rw [familyQ,cover_equation _ _ (residualY U W),atPair_member,hl,hr]
    simp [ordinate]
  refine ⟨he,fun ho => (h.denominators i).2 ?_⟩
  simp [muDen,← he,ho]

omit [CharZero M] in
theorem RegularPencil.seven_data (h : RegularPencil x t U W z) (i : Fin 3) (m : Label) :
    let p := markedPair U W z i (x m) (t m)
    p.1 ≠ 0 ∧ p.2^2 = quarticAt (centered U W z i) p.1 := by
  refine ⟨sub_ne_zero.mpr (h.eighth m).symm,?_⟩
  dsimp only [markedPair,centered]
  rw [shift_eval,add_sub_cancel,familyQ,cover_equation _ _ (t m),atPair_member,
    h.left.points,h.right.points]
  ring

theorem RegularPencil.centered_elliptic (h : RegularPencil x t U W z) (i : Fin 3) :
    (pointed (centered U W z i)).IsElliptic :=
  pointed_elliptic (by rw [centered,shift_den]; exact (h.denominators i).1)

theorem RegularPencil.marked (h : RegularPencil x t U W z)
    (hx : RootLabels a b c x) (i : Fin 3) :
    let Q := centered U W z i
    let q := ordinate U W z i
    let V := pointed Q
    let P := markedSeven U W z i x t
    letI := h.centered_elliptic i
    V.j = familyJ U W z i ∧
    V.toProjective.Nonsingular (homogeneous Q q 0 q) ∧ homogeneous Q q 0 q ≈ ![0,1,0] ∧
    (∀ m, V.toAffine.Nonsingular (P m).1 (P m).2) ∧ Function.Injective P := by
  intro Q q V P
  letI : V.IsElliptic := h.centered_elliptic i
  obtain ⟨hq,hn⟩ := h.origin_data hx i
  obtain ⟨ho,he⟩ := origin hq hn
  refine ⟨pointed_shift (h.denominators i).1 _,ho,he,?_,?_⟩
  · intro m
    obtain ⟨hr,hs⟩ := h.seven_data i m
    exact (Affine.equation_iff_nonsingular (W := V)).mp
      ((graph_image Q hn hr _).forward hq hn hr hs)
  · intro m n hp
    have hi := image_injective hq hn
    have heq : markedPair U W z i (x m) (t m) = markedPair U W z i (x n) (t n) :=
      hi (h.seven_data i m) (h.seven_data i n) hp
    exact hx.inj (sub_left_inj.mp (congrArg Prod.fst heq))

end Septic.Diagram
