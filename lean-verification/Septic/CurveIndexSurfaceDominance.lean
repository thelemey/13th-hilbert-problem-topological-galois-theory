import Septic.CurveIndexSurfaceReverse
import Septic.CurveIndexSurfaceSwap
import Septic.CurveIndexSurfaceRank

/-! Записка 04. §7. Доминантность обратной проекции при наличии r независимых координат базы. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions Cost
open scoped Classical IntermediateField TensorProduct
variable {k M J : Type} [Field k] [Field M] [Algebra k M] [Fintype J]
    {m r : ℕ} {A : Fin r × J → M} {z w : Fin (m+r) → M}
    {H : J → MvPolynomial (Fin (m+r)) k} {j : J}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]

theorem Meets.dominance [CharZero M] (h : Meets H A z)
    (hj : aeval z (H j) = 1) (hz : Moments m z) (hi : AlgebraicIndependent k A)
    {s : Fin r → {l : J // l ≠ j}} {q : Fin r → k} (hq : AlgebraicIndependent F q)
    (hs : ∀ i, aeval z (H (s i).val) = algebraMap k M (q i)) :
    ∃ t : Fin r ↪ Fin (m+r), AlgebraicIndependent (cutBase F A) (z ∘ t) := by
  let D := adjoin F (Set.range z)
  have he : Algebra.trdeg k (adjoin k (Set.range z)) = #(Fin r) := by
    rw [mk_fin,h.cone_rank (ne_of_eq_of_ne hj one_ne_zero) hz hi]
  obtain ⟨t,ht⟩ := select_coordinates he.ge
  have hm (i) : (z ∘ t) i ∈ D := subset_adjoin F _ (Set.mem_range_self (t i))
  have hd : Algebra.trdeg F D ≤ #(Fin r) := by
    rw [mk_fin];exact cone_bound F hz
  have hq' := independent_swap hq ht hm hd
  have hh : AlgebraicIndependent D (fun i => aeval z (H (s i).val)) := by
    rw [show (fun i => aeval z (H (s i).val)) = algebraMap k M ∘ q from funext hs]
    exact hq'
  have hb := h.matrix_over_point (s:=s) hj hi he.le hh
  exact ⟨t,independent_exchange (ht.restrictScalars (algebraMap F k).injective) hm hb⟩

omit [Fintype J] in
theorem cone_dominant [CharZero M] {t : Fin r ↪ Fin (m+r)}
    (hz : Moments m z) (ht : AlgebraicIndependent k (z ∘ t)) :
    Algebra.trdeg k (adjoin k (Set.range z)) = (r : Cardinal) := by
  refine le_antisymm (cone_bound k hz) ?_
  have hl := adjoin.mono k (Set.range (z ∘ t)) (Set.range z) (Set.range_comp_subset_range t z)
  have he := trdeg_le_of_injective (inclusion hl) (inclusion hl).injective
  rwa [independent_trdeg ht,mk_fin] at he

end Septic.CurveIndex
