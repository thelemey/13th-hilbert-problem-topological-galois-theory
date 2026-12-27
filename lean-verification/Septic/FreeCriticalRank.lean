import Septic.FixedPointsVelocity
import Septic.DiagramParameters

/-! Записка 47. Для ранга три достаточно независимости
критических точек над полем кривой. Не требуется заранее
заданного действия на пучке или на упорядоченной паре полюсов. -/
namespace Septic.Diagram
open IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {p q : M}
    {x t : Label → M} {D : IntermediateField k M} {A U W : Form M} {z : Row M}

theorem critical_distinct [CharZero M] (ht : ∀ i, t i ∈ D) (hi : Function.Injective t)
    (hp : Transcendental D p) (hq : Transcendental D⟮p⟯ q) :
    Function.Injective (criticalImage p q t) := by
  intro i l he
  have hn := moving_distinct hq
  have hh (n) := second_pole hq (ht n)
  unfold criticalImage at he
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h|h
  · exact moving_injective hi hn hh h
  · change moving p q (t i) = -moving p q (t l) at h
    unfold moving at h
    rw [← neg_div,div_eq_div_iff (hh i) (hh l)] at h
    let B := D⟮p⟯
    have hu : t i + t l - 2*p ≠ 0 := by
      intro hz
      have he : p = (t i+t l)/2 := by
        apply (eq_div_iff two_ne_zero).mpr
        linear_combination -hz
      exact distinct_from_pole hp (D.div_mem (D.add_mem (ht i) (ht l)) (by simp))
        (sub_eq_zero.mpr he.symm)
    have hm (n) : t n ∈ B := B.algebraMap_mem (⟨_,ht n⟩ : D)
    have ha : p ∈ B := mem_adjoin_simple_self D p
    have he : q = (2*t i*t l - (t i+t l)*p) / (t i+t l-2*p) := by
      apply (eq_div_iff hu).mpr
      linear_combination -h
    have hc : (2*t i*t l - (t i+t l)*p) / (t i+t l-2*p) ∈ B :=
      B.div_mem (B.sub_mem (B.mul_mem (B.mul_mem (by simp) (hm i)) (hm l))
        (B.mul_mem (B.add_mem (hm i) (hm l)) ha))
        (B.sub_mem (B.add_mem (hm i) (hm l)) (B.mul_mem (by simp) ha))
    exact (distinct_from_pole hq hc (sub_eq_zero.mpr he.symm)).elim

theorem critical_rank [CharZero k] [IsAlgClosed k] [CharZero M]
    (hd : Algebra.trdeg k D = 1) (hm : Algebra.trdeg k M = 3)
    (ht : ∀ i, t i ∈ D) (hi : Function.Injective t) (r : Realizes k t)
    (hp : Transcendental D p) (hq : Transcendental D⟮p⟯ q) :
    crossRank k (criticalImage p q t) = 3 := by
  let y := criticalImage p q t
  apply le_antisymm ((crossRank_le k y).trans hm.le)
  by_contra! h
  obtain ⟨d,hz,hv⟩ := exists_direction (crossField k y) (h.trans_eq hm.symm)
  have he := velocity_of_normalized d (critical_distinct ht hi hp hq)
    (fun i => hv _ (subset_adjoin k _ (Set.mem_range_self i)))
  exact hz (moving_rigid hd hm ht hi r hp hq d he)

end Septic.Diagram
