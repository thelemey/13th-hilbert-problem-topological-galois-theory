import Septic.SpeedChoice
import Septic.SpeedLog
import Septic.RankThreeArrows
import Septic.SepticThreeArrows

/-! Записка 48. На подготовленной диаграмме при общем выборе
семёрки на кривой выполнено условие полноты W+zW. -/
namespace Septic
open IntermediateField Diagram
variable {k M : Type} [Field k] [Field M] [Algebra k M] {p q : M}
    {x t : Label → M} {D : IntermediateField k M} {U W : Form M} {z : Row M}

def FullLog (k : Type) [Field k] [Algebra k M] (z : Label → M) :=
  logSpan k z ⊔ timesSpan z (logSpan k z) = ⊤

structure StrongArrows (k : Type) [Field k] [Algebra k M] (x t : Label → M)
    (A : Form M) (p q : M) : Prop extends RankThreeArrows k x t A p q where
  numerator : ∀ i, t i-p ≠ 0
  denominator : ∀ i, t i-q ≠ 0
  full : FullLog k (criticalImage p q t)
  j : Transcendental k (jInvariant (branchQuartic A))

theorem Prepared.strong [CharZero k] [IsAlgClosed k] [CharZero M] [IsAlgClosed M]
    (h : Prepared D x t U W z)
    (hd : Algebra.trdeg k D = 1) (hm : Algebra.trdeg k M = 3)
    (ht : ∀ i, t i ∈ D) (hi : Function.Injective t) (r : Realizes k t)
    (d : Derivation k M M)
    (hs : ∀ p q : M, AlgebraicIndependent D ![q,p] →
      speedDet t (d ∘ t) p q ≠ 0) (i : Fin 3) :
    ∃ p q, StrongArrows k x t (member U W (z i)) p q := by
  obtain ⟨p,q,hc,ha⟩ := (h.regular.diagram i).arrows (h.relative.s i) hd hm ht hi r
  obtain ⟨hp,hq⟩ := independent_pair_iff.mp hc
  have hn (l) := distinct_from_pole hp (ht l)
  have he (l) := second_pole hq (ht l)
  have hr := crossRank_curve r hi D hd ht
  obtain ⟨_,hj⟩ := h.full
  exact ⟨p,q,ha,hn,he,speed_sum hm d (moving_distinct hq) hn he hr ha.distinct ha.rank
    (hs p q hc),hj.independent.transcendental i⟩

end Septic
