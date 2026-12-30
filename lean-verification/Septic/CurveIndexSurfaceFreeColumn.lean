import Septic.CurveIndexSurfaceOffRank

/-! Записка 04. §7. Независимость всех оставшихся коэффициентов над полем точки. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k M I J U : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A B : I × J → M} {z w : U → M} {H : J → MvPolynomial U k} {j : J}

theorem independent_by_size {ι : Type} [Finite ι] {y : ι → M}
    (ht : #ι ≤ Algebra.trdeg k (adjoin k (Set.range y))) : AlgebraicIndependent k y := by
  let D := adjoin k (Set.range y)
  let Y := innerPoint k y
  have he : adjoin k (Set.range Y) = ⊤ := by
    apply IntermediateField.map_injective D.val
    rw [adjoin_map,← Set.range_comp]
    rw [show D.val ∘ Y = y from rfl]
    change D = _
    ext z
    exact ⟨fun hz => ⟨⟨z,hz⟩,trivial,rfl⟩,by rintro ⟨a,_,rfl⟩;exact a.property⟩
  have ha : Algebra.IsAlgebraic (adjoin k (Set.range Y)) D :=
    ⟨fun b => algebraic_mem_of (show b ∈ adjoin k (Set.range Y) by rw [he];trivial)⟩
  letI := IntermediateField.isAlgebraic_adjoin_iff_top.mp ha
  have hu := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k Y ht).1
  exact (D.val.algebraicIndependent_iff D.val.injective).mpr hu

theorem Meets.free (h : Meets H A z) (hj : aeval z (H j) ≠ 0)
    (hi : AlgebraicIndependent k A) (hr : Algebra.trdeg k (adjoin k (Set.range z)) ≤ #I) :
    AlgebraicIndependent (adjoin k (Set.range z)) (offColumn A j) := by
  let E := adjoin k (Set.range z)
  let T := adjoin E (Set.range (offColumn A j))
  let a (p : I × J) : T := ⟨A p,h.matrix_mem hj p⟩
  let e : T →ₐ[k] M := (T.restrictScalars k).val
  have ha : AlgebraicIndependent k a := AlgebraicIndependent.of_comp e hi
  have hh := (column_card I j).trans ha.cardinalMk_le_trdeg
  rw [← trdeg_add_eq k E (A:=T)] at hh
  have hu := hh.trans (add_le_add_right hr (Algebra.trdeg E T))
  rw [add_comm (#I),add_comm (#I)] at hu
  exact independent_by_size ((add_le_add_iff_of_lt_aleph0 mk_lt_aleph0).mp hu)

theorem Meets.rank_lower (h : Meets H A z) (hj : aeval z (H j) ≠ 0)
    (hi : AlgebraicIndependent k A) :
    #I ≤ Algebra.trdeg k (adjoin k (Set.range z)) := by
  let E := adjoin k (Set.range z)
  let T := adjoin E (Set.range (offColumn A j))
  let a (p : I × J) : T := ⟨A p,h.matrix_mem hj p⟩
  let e : T →ₐ[k] M := (T.restrictScalars k).val
  have ha : AlgebraicIndependent k a := AlgebraicIndependent.of_comp e hi
  have hh := (column_card I j).trans ha.cardinalMk_le_trdeg
  rw [← trdeg_add_eq k E (A:=T)] at hh
  have hu := hh.trans (add_le_add_left (trdeg_generators E (offColumn A j)) (Algebra.trdeg k E))
  exact (add_le_add_iff_of_lt_aleph0 mk_lt_aleph0).mp hu

end Septic.CurveIndex
