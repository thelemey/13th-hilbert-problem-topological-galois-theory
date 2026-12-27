import Septic.SmoothProjective

/-! Записка 47. Рациональные карты с уравнения (2,2)
на кривую Вейерштрасса и обратно. Условия их определения
задаются на первой проективной прямой. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R] {M : Type} [Field M] {A : Form M} {x t r : M}

def liftCover (A : Form M) (P : M × M) : M × M := (P.1,alongT A P.1 P.2)

def lowerCover (A : Form M) (P : M × M) : M × M :=
  (P.1,(P.2 - specialize A P.1 1) / (2 * specialize A P.1 2))

def diagramToCurve (A : Form M) (r : M) :=
  toCubic r (quarticD (branchQuartic A) r) ∘ liftCover A

def curveToDiagram (A : Form M) (r : M) :=
  lowerCover A ∘ fromCubic r (quarticD (branchQuartic A) r)

def diagramOpen (A : Form M) (r : M) (P : M × M) : Prop :=
  P.1-r ≠ 0 ∧ specialize A P.1 2 ≠ 0

def cubicOpen (A : Form M) (r : M) (P : M × M) : Prop :=
  P.1 ≠ 0 ∧ specialize A (r + quarticD (branchQuartic A) r / P.1) 2 ≠ 0

variable [CharZero M]

theorem lower_lift (A : Form M) {P : M × M} (h : specialize A P.1 2 ≠ 0) :
    lowerCover A (liftCover A P) = P := by
  ext
  · rfl
  · simp only [lowerCover,liftCover,alongT,add_sub_cancel_left]
    field_simp

theorem lift_lower (A : Form M) {P : M × M} (h : specialize A P.1 2 ≠ 0) :
    liftCover A (lowerCover A P) = P := by
  ext
  · rfl
  · simp only [lowerCover,liftCover,alongT]
    field_simp
    ring

theorem on_root_model (h : jDen (branchQuartic A) ≠ 0) (hr : quarticAt (branchQuartic A) r = 0)
    {P : M × M} (hp : diagramOpen A r P) :
    let Y := diagramToCurve A r P
    (rootModel (branchQuartic A) r).toAffine.Equation Y.1 Y.2 ↔ atPair A P.1 P.2 = 0 := by
  have he := root_equation h hr (P := liftCover A P) hp.1
  refine he.trans ?_
  change alongT A P.1 P.2 ^ 2 = quarticAt (branchQuartic A) P.1 ↔ _
  rw [cover_equation A P.1 P.2]
  have hn := mul_ne_zero (show (4 : M) ≠ 0 by norm_num) hp.2
  rw [eq_sub_iff_add_eq,add_eq_left,mul_eq_zero,or_iff_right hn]

theorem diagram_forward (h : jDen (branchQuartic A) ≠ 0) (hr : quarticAt (branchQuartic A) r = 0)
    {P : M × M} (hp : diagramOpen A r P) :
    cubicOpen A r (diagramToCurve A r P) ∧ curveToDiagram A r (diagramToCurve A r P) = P := by
  have hn := quartic_simple h hr
  have he := from_to_cubic hn (r := r) (P := liftCover A P) hp.1
  refine ⟨⟨mul_ne_zero hn (inv_ne_zero hp.1),?_⟩,(congrArg (lowerCover A) he).trans (lower_lift _ hp.2)⟩
  change specialize A (fromCubic r (quarticD (branchQuartic A) r) (toCubic r (quarticD (branchQuartic A) r) (liftCover A P))).1 2 ≠ 0
  rw [he]
  exact hp.2

theorem diagram_inverse (h : jDen (branchQuartic A) ≠ 0) (hr : quarticAt (branchQuartic A) r = 0)
    {Y : M × M} (hy : cubicOpen A r Y) :
    diagramOpen A r (curveToDiagram A r Y) ∧ diagramToCurve A r (curveToDiagram A r Y) = Y := by
  have hn := quartic_simple h hr
  have he := lift_lower A (P := fromCubic r (quarticD (branchQuartic A) r) Y) hy.2
  refine ⟨⟨?_,hy.2⟩,(congrArg (toCubic r _) he).trans (to_from_cubic r hn hy.1)⟩
  change r + quarticD (branchQuartic A) r / Y.1 - r ≠ 0
  rw [add_sub_cancel_left]
  exact div_ne_zero hn hy.1

end Septic.Diagram
