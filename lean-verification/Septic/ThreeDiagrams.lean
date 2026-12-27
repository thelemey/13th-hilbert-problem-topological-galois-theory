import Septic.BranchPresentation
import Septic.EllipticDiagram
import Septic.SepticThreeArrows

/-! Записка 47, теорема 1. Для всех пар непостоянных стрелок
с однородными представителями степени два проверяем существование
и единственность номера диаграммы с точностью до общей замены цели. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x t : Label → Ω}

def ThreeDiagrams (k : Type) [Field k] [Algebra k Ω] (x t : Label → Ω) : Prop :=
  ∃ (U W : Form Ω) (z p q r : Row Ω),
    RegularPencil x t U W z ∧
    (∀ i, let A := member U W (z i)
          RankThreeArrows k x t A (p i) (q i) ∧
          (branchPresentation A (p i) (q i)).Through x t ∧
          SeparateBranches A (p i) (q i) ∧ EllipticDiagram A (r i) (familyJ U W z i)) ∧
    (∀ B : Presentation Ω, B.Through x t →
      ∃! i, B.SameTarget (branchPresentation (member U W (z i)) (p i) (q i))) ∧
    IsTranscendenceBasis k (familyJ U W z) ∧ wedge k (familyJ U W z) ≠ 0 ∧
    ∀ i l n, i ≠ l →
      AlgebraicIndependent k ![familyJ U W z i,familyJ U W z l,familyMu U W z n]

omit [CharZero k] [IsAlgClosed k] in
theorem ThreeArrows.diagrams (h : ThreeArrows k x t) : ThreeDiagrams k x t := by
  obtain ⟨U,W,z,hz,ha,hj⟩ := h
  choose p q hp using ha
  have he (i) : ∃ r, EllipticDiagram (member U W (z i)) r (familyJ U W z i) :=
    elliptic_diagram (hz.denominators i).1
  choose r hr using he
  have hs (i) := (hz.diagram i).presentation (hp i).critical (hp i).different
  have ht (i) := (hz.diagram i).through (hs i)
  refine ⟨U,W,z,p,q,r,hz,fun i => ⟨hp i,ht i,(hz.diagram i).separate (hr i).smooth
    (hp i).critical (hp i).different,hr i⟩,?_,hj⟩
  intro B hb
  obtain ⟨i,hi,hu⟩ := hz.complete hb.nonzero B.determinant_zero hb.points
  exact ⟨i,(Presentation.target_iff (ht i)).mpr (hi.trans (hs i).symm),
    fun l hl => hu l (hl.scaled.trans (hs l))⟩

omit [CharZero k] [IsAlgClosed k] [CharZero Ω] [IsAlgClosed Ω] in
theorem ThreeDiagrams.arrows (h : ThreeDiagrams k x t) : ThreeArrows k x t := by
  obtain ⟨U,W,z,p,q,_,hz,hp,_,hj⟩ := h
  exact ⟨U,W,z,hz,fun i => ⟨p i,q i,(hp i).1⟩,hj⟩

theorem septic_three_diagrams (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    SolvableByTower K L ↔ ∃ E : IntermediateField k Ω, FullStage L E ∧
      ∃ (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (t : Label → stageField L E),
        PermutesSeven π (stageValue L E ∘ labelIn K x) ∧ PermutesSeven π t ∧
        Function.Injective t ∧ crossRank k t = 1 ∧ ThreeDiagrams k x ((stageField L E).val ∘ t) := by
  intro K L
  refine Iff.trans (septic_three_arrows hi hx ht) ?_
  constructor
  · rintro ⟨E,s,π,t,hπ,hp,hin,hr,ha⟩
    exact ⟨E,s,π,t,hπ,hp,hin,hr,ha.diagrams⟩
  · rintro ⟨E,s,π,t,hπ,hp,hin,hr,ha⟩
    exact ⟨E,s,π,t,hπ,hp,hin,hr,ha.arrows⟩

end Septic
