import Septic.ArrowDegree
import Septic.FreeCriticalRank
import Septic.PencilOpen

/-! Записка 47, §8. Для каждой из трёх ветвей существуют
две стрелки точной степени два с общей семёркой ранга три. -/
namespace Septic.Diagram
open IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {p q : M}
    {x t : Label → M} {D : IntermediateField k M} {A U W : Form M} {z : Row M}
open Polynomial

structure RankThreeArrows (k : Type) [Field k] [Algebra k M] (x t : Label → M)
    (A : Form M) (p q : M) : Prop where
  critical : CriticalPairData (chart A) p q
  different : p ≠ q
  equation : ∀ r s : M, aeval r (arrowFactor A q) * (s-p)^2 -
    aeval r (arrowFactor A p) * (s-q)^2 = 2*p*q*(p-q)*atPair A r s
  left : FractionValues (arrowFactor A p) (arrowFactor A q) x (criticalImage p q t)
  right : FractionValues (criticalFactor p) (criticalFactor q) t (criticalImage p q t)
  left_degree : max (arrowFactor A p).natDegree (arrowFactor A q).natDegree = 2
  left_coprime : IsCoprime (arrowFactor A p) (arrowFactor A q)
  right_degree : (criticalFactor p).natDegree = 2 ∧ (criticalFactor q).natDegree = 2
  right_coprime : IsCoprime (criticalFactor p) (criticalFactor q)
  distinct : Function.Injective (criticalImage p q t)
  rank : crossRank k (criticalImage p q t) = 3

theorem DiagramAt.arrows [CharZero k] [IsAlgClosed k] [CharZero M] [IsAlgClosed M]
    (h : DiagramAt x t A) (hs : AlgebraicIndependent D (chart A))
    (hd : Algebra.trdeg k D = 1) (hm : Algebra.trdeg k M = 3)
    (ht : ∀ i, t i ∈ D) (hi : Function.Injective t) (r : Realizes k t) :
    ∃ p q, AlgebraicIndependent D ![q,p] ∧ RankThreeArrows k x t A p q := by
  obtain ⟨p,q,hc,hp,hq⟩ := independent_critical hs
  have hn := moving_distinct hq
  have he := sub_ne_zero.mp hn
  have hw (i) := second_pole hq (ht i)
  exact ⟨p,q,independent_pair_iff.mpr ⟨hp,hq⟩,hc,he,arrow_identity h hc,
    arrow_values h hc hn hw,critical_values p q (fun i => sub_ne_zero.mp (hw i)),
    arrow_max h hc hn,arrow_coprime h hc hn,⟨critical_degree p,critical_degree q⟩,
    critical_coprime he,critical_distinct ht hi hp hq,critical_rank hd hm ht hi r hp hq⟩

end Septic.Diagram
