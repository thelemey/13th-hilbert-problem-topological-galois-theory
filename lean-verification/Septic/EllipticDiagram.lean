import Septic.CoverDomain
import Septic.BranchDisjoint

/-! Записка 47. У гладкой диаграммы есть явная эллиптическая
модель с предписанным j. Карты заданы рациональными формулами
на непустых открытых множествах. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R] {M : Type} [Field M] {A : Form M} {x t r : M}

def planePart (A : Form M) (r : M) : Set (M × M) :=
  {P | diagramOpen A r P ∧ atPair A P.1 P.2 = 0}

def cubicPart (A : Form M) (r : M) : Set (M × M) :=
  {Y | cubicOpen A r Y ∧ (rootModel (branchQuartic A) r).toAffine.Equation Y.1 Y.2}

structure EllipticDiagram (A : Form M) (r j : M) : Prop where
  smooth : SmoothDiagram A
  branch : quarticAt (branchQuartic A) r = 0
  elliptic : (rootModel (branchQuartic A) r).IsElliptic
  invariant : letI := elliptic
              (rootModel (branchQuartic A) r).j = j
  finite : {x : M | x-r = 0 ∨ specialize A x 2 = 0}.Finite
  nonempty : (planePart A r).Nonempty
  forward : Set.MapsTo (diagramToCurve A r) (planePart A r) (cubicPart A r)
  backward : Set.MapsTo (curveToDiagram A r) (cubicPart A r) (planePart A r)
  inverse : Set.InjOn (diagramToCurve A r) (planePart A r) ∧
    Set.LeftInvOn (curveToDiagram A r) (diagramToCurve A r) (planePart A r) ∧
    Set.LeftInvOn (diagramToCurve A r) (curveToDiagram A r) (cubicPart A r)

theorem elliptic_diagram [CharZero M] [IsAlgClosed M] (h : jDen (branchQuartic A) ≠ 0) :
    ∃ r, EllipticDiagram A r (jInvariant (branchQuartic A)) := by
  obtain ⟨r,hr⟩ := quartic_root h
  have hl : Set.LeftInvOn (curveToDiagram A r) (diagramToCurve A r) (planePart A r) :=
    fun _ hp => (diagram_forward h hr hp.1).2
  refine ⟨r,smooth_diagram h,hr,root_elliptic h hr,root_j h hr,finite_bad_x h r,
    diagram_open_nonempty h r,?_,?_,hl.injOn,hl,fun _ hy => (diagram_inverse h hr hy.1).2⟩
  · intro P hp
    exact ⟨(diagram_forward h hr hp.1).1,(on_root_model h hr hp.1).mpr hp.2⟩
  · intro Y hy
    obtain ⟨hp,he⟩ := diagram_inverse h hr hy.1
    exact ⟨hp,(on_root_model h hr hp).mp (by rw [he]; exact hy.2)⟩

end Septic.Diagram
