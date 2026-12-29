import Septic.MarkedOrbit
import Septic.ShiftedChange

/-! Записка 49, §6. Первая стрелка пучка в отмеченной модели
есть проекция по смене знака после сдвига. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {B : IntermediateField k M} {x t : Label → M} {U W : Form M} {z : Row M}
    {Q : Quartic M} {q r a b c : M}

theorem chord_pair (hq : q^2 = Q 0) (hn : q ≠ 0) (hx : ∀ i, x i-r ≠ 0) :
    ProjectivePair x (fun i => chord Q q (x i-r)) := by
  refine ⟨Q 1,4*Q 0-Q 1*r,2*q,-2*q*r,?_,fun i => ?_⟩
  · convert mul_ne_zero (mul_ne_zero (show (-8:M) ≠ 0 by norm_num) hn)
      (show Q 0 ≠ 0 by rw [← hq]; exact pow_ne_zero 2 hn) using 1
    ring
  · linear_combination chord_mul Q hn (hx i)

theorem RegularPencil.first_axis [IsAlgClosed M] (h : RegularPencil x t U W z)
    (hx : RootLabels a b c x) (n : Fin 3)
    (ho : Cubic.Orbit B (fun m => (markedSeven U W z n x t m).1))
    (hQ : ∀ i, centered U W z n i ∈ B) :
    Cubic.Shifted (h.points hx n) x := by
  let Q := centered U W z n
  let q := ordinate U W z n
  letI := h.centered_elliptic n
  obtain ⟨hq,hn⟩ := h.origin_data hx n
  have hd : mateX Q ∈ B := by
    rw [mateX,sq]
    exact B.sub_mem (B.div_mem (B.mul_mem (hQ 1) (hQ 1))
      (B.mul_mem (by norm_num) (hQ 0))) (hQ 2)
  obtain ⟨h₂,h₄,h₆⟩ := pointed_over hQ
  have hs : (-mateY Q q)^2 = Cubic.cubicRhs (pointed Q) (mateX Q) := by
    rw [neg_sq]
    exact (Cubic.on_iff rfl rfl).mp (mate_point hq hn)
  have he (m) : x m - residualX U W ≠ 0 := (h.seven_data n m).1
  refine ho.shifted rfl rfl hs hd h₂ h₄ h₆ (h.marked hx n).2.2.2.1
    (chord_pair hq hn he) ?_
  intro m
  let p := markedPair U W z n (x m) (t m)
  have hh := (graph_image Q hn (he m) p.2).chord_line hq hn (he m) (h.seven_data n m).2
  change chord Q q (x m-residualX U W)*((Pointed.image Q q (x m-residualX U W) p.2).1 -
    mateX Q) = (Pointed.image Q q (x m-residualX U W) p.2).2 - -mateY Q q
  linear_combination -hh

end Septic.Diagram
