import Septic.CurveIndexLinearOrbit
import Septic.CurveIndexSurfaceDominance

/-! Записка 04. §7, лемма 4. Обратная проекция на аффинную цель произвольной размерности. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k M J U : Type} [Field k] [Field M] [Algebra k M] [Fintype J]
    {r : ℕ} {A B : Fin r × J → M} {z w : U → M} {H : J → MvPolynomial U k} {j : J}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]
variable {C₀ : Type} [Field C₀] [Algebra C₀ M] {P : Ideal (MvPolynomial U C₀)}

theorem Meets.affine_dominance [Finite U] [IsAlgClosed C₀] [IsAlgClosed M]
    (h : Meets H A z) (hj : aeval z (H j) = 1) (hi : AlgebraicIndependent k A)
    (hp : P.IsPrime) (hd : BoundedCoordinates r (vanishingIdeal F (zeroLocus M P)))
    (hz : z ∈ zeroLocus M P)
    {s : Fin r → {l : J // l ≠ j}} {q : Fin r → k} (hq : AlgebraicIndependent F q)
    (hs : ∀ i, aeval z (H (s i).val) = algebraMap k M (q i)) :
    ∃ t : Fin r ↪ U, AlgebraicIndependent (cutBase F A) (z ∘ t) := by
  let D := adjoin F (Set.range z)
  have he : Algebra.trdeg k (adjoin k (Set.range z)) = #(Fin r) := by
    refine le_antisymm ?_ (h.rank_lower (ne_of_eq_of_ne hj one_ne_zero) hi)
    rw [mk_fin]
    exact variety_bound (point_relations hz) (geometric_bound hp hd)
  obtain ⟨t,ht⟩ := select_coordinates he.ge
  have hm (i) : (z ∘ t) i ∈ D := subset_adjoin F _ (Set.mem_range_self (t i))
  have hl : Algebra.trdeg F D ≤ #(Fin r) := by
    rw [mk_fin]
    exact variety_bound (point_relations hz) (geometric_bound hp hd)
  have hh : AlgebraicIndependent D (fun i => aeval z (H (s i).val)) := by
    rw [show (fun i => aeval z (H (s i).val)) = algebraMap k M ∘ q from funext hs]
    exact independent_swap hq ht hm hl
  have hb := h.matrix_over_point (s:=s) hj hi he.le hh
  exact ⟨t,independent_exchange (ht.restrictScalars (algebraMap F k).injective) hm hb⟩

end Septic.CurveIndex
