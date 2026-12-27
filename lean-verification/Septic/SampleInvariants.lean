import Septic.SampleBranches
import Septic.ResultantMatch
import Septic.QuarticValues

/-! Записка 47. Невырожденные квартики, отмеченная абсцисса
и обе функции на трёх ветвях в характеристике нуль. -/
namespace Septic.Diagram
variable {M : Type} [Field M]

def familyQ (U W : Form M) (z : Row M) (i : Fin 3) := branchQuartic (member U W (z i))

def familyJ (U W : Form M) (z : Row M) (i : Fin 3) := jInvariant (familyQ U W z i)

def familyMu (U W : Form M) (z : Row M) (i : Fin 3) :=
  muInvariant (familyQ U W z i) (residualX U W)

end Septic.Diagram

namespace Septic.Diagram.Sample
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M}
    {U W : Form M} {z : Row M}

theorem PencilAt.residual (h : PencilAt V j d x T U W) :
    JetMatch V j d (residualX U W) eighthX :=
  h.left_data.eighth h.right_data resultant_lead eighth_sum

theorem BranchesAt.quartics (h : BranchesAt V j d U W z) (hp : PencilAt V j d x T U W)
    (i : Fin 3) : QuarticMatch V j d (familyQ U W z i) (Sample.quartics i) := by
  rw [← quartic_eq]
  exact (h.member_data hp i).quartic

theorem BranchesAt.good (h : BranchesAt V j d U W z) (hp : PencilAt V j d x T U W)
    (i : Fin 3) : jDen (familyQ U W z i) ≠ 0 ∧ muDen (familyQ U W z i) (residualX U W) ≠ 0 :=
  ⟨(h.quartics hp i).disc.ne_zero (quartic_good i).1,
   ((h.quartics hp i).mu_den hp.residual).ne_zero (quartic_good i).2⟩

theorem BranchesAt.j_match (h : BranchesAt V j d U W z) (hp : PencilAt V j d x T U W)
    (i : Fin 3) : JetMatch V j d (familyJ U W z i) (jValues i) :=
  (h.quartics hp i).j_value (quartic_good i).1 (j_equations i)

theorem BranchesAt.mu_match (h : BranchesAt V j d U W z) (hp : PencilAt V j d x T U W)
    (i : Fin 3) : JetMatch V j d (familyMu U W z i) (muValues i) :=
  (h.quartics hp i).mu_value hp.residual (quartic_good i).2 (mu_equations i)

theorem BranchesAt.j_distinct (h : BranchesAt V j d U W z) (hp : PencilAt V j d x T U W) :
    Function.Injective (familyJ U W z) := by
  intro i l he
  by_contra hn
  exact j_separate i l hn (j.injective
    ((h.j_match hp i).scalar.unique (he.symm ▸ (h.j_match hp l).scalar)))

end Septic.Diagram.Sample
