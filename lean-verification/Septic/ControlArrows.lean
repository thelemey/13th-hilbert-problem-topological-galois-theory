import Septic.ControlBranch
import Septic.RankThreeArrows

/-! Записка 49, предложение 3. Из дифференциального условия
получаем ранг три для двойных отношений общей семёрки образов
двух рациональных функций степени ровно два. -/
namespace Septic.Control
open Diagram IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {d : Fin 3 → Derivation k M M} {x t : Label → M} {A U W : Form M} {z : Row M}

def Arrows (k : Type) [Field k] [Algebra k M] (x t : Label → M)
    (U W : Form M) (z : Row M) :=
  ∀ n, ∃ p q, RankThreeArrows k x t (member U W (z n)) p q

theorem minor_rank (hm : Algebra.trdeg k M = 3) {I : Fin 3 → Label}
    (hd : determinant (Diagram.jacobian d (normalized t ∘ I)) ≠ 0) : crossRank k t = 3 := by
  have he := independent_of_jacobian hd
  let y (i : Fin 3) : crossField k t :=
    ⟨_,subset_adjoin k _ (Set.mem_range_self (I i))⟩
  have hh : AlgebraicIndependent k y := AlgebraicIndependent.of_comp (crossField k t).val he
  exact le_antisymm ((crossRank_le k t).trans hm.le)
    (by simpa using hh.cardinalMk_le_trdeg)

theorem arrows [IsAlgClosed M] (hm : Algebra.trdeg k M = 3)
    (h : RegularPencil x t U W z) (hb : Branches d t U W z) : Arrows k x t U W z := by
  intro n
  obtain ⟨p,q,I,hc,he,hw,hi,hI⟩ := hb n
  have hn := sub_ne_zero.mpr he
  have ha := h.diagram n
  exact ⟨p,q,hc,he,arrow_identity ha hc,
    arrow_values ha hc hn hw,critical_values p q (fun i => sub_ne_zero.mp (hw i)),
    arrow_max ha hc hn,arrow_coprime ha hc hn,⟨critical_degree p,critical_degree q⟩,
    critical_coprime he,hi,minor_rank hm hI⟩

end Septic.Control
