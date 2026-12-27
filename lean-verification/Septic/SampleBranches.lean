import Septic.SamplePencil
import Septic.DiagramCubicLift

/-! Записка 47. Существование трёх различных ветвей в общем слое.
Их значения и первые производные редуцируются к заданным данным. -/
namespace Septic.Diagram.Sample
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M}

theorem branch_slope (i : Fin 3) :
    ((cubic leftForm rightForm).derivative.eval (branches i)).fst ≠ 0 := by
  rw [scalar_derivative,cubic_map]
  exact simple_branches i

variable {U W : Form M} {z : Row M}

structure BranchesAt (V : ValuationSubring M) (j : F →+* Resid V)
    (d : Fin 3 → Derivation k M M) (U W : Form M) (z : Row M) : Prop where
  lead : determinant W ≠ 0
  distinct : Function.Injective z
  roots : ∀ i, determinant (member U W (z i)) = 0
  data : ∀ i, JetMatch V j d (z i) (branches i)

theorem PencilAt.lift [IsAlgClosed M] (h : PencilAt V j d x T U W) :
    ∃ z, BranchesAt V j d U W z := by
  choose z hz he using fun i => h.left_data.lift_branch h.right_data top_det
    (branch_equations i) (branch_slope i)
  refine ⟨z,h.right_data.det.ne_zero top_det,?_,hz,he⟩
  intro i l hi
  by_contra hn
  exact distinct_branches i l hn (j.injective ((he i).scalar.unique (hi.symm ▸ (he l).scalar)))

theorem BranchesAt.exhaust (h : BranchesAt V j d U W z) (r : M) :
    determinant (member U W r) = 0 ↔ ∃ i, z i = r := by
  have hd := cubic_degree U W h.lead
  rw [← cubic_eval]
  apply full_root_list h.distinct
  · intro hn; simp [hn] at hd
  · exact hd
  · intro i; rw [cubic_eval,h.roots]

theorem BranchesAt.member_data (h : BranchesAt V j d U W z)
    (hp : PencilAt V j d x T U W) (i : Fin 3) :
    FormMatch V j d (member U W (z i)) (forms i) := by
  rw [← member_eq]
  exact hp.left_data.pencil hp.right_data (h.data i)

end Septic.Diagram.Sample
