import Septic.CurveIndexSurfaceFreeColumn

/-! Записка 04. §7. Конечность поля сечения над полем матрицы. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k M I J U : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A B : I × J → M} {z w : U → M} {H : J → MvPolynomial U k} {j : J}

omit [Fintype I] in
theorem Meets.upper (h : Meets H A z) (hj : aeval z (H j) ≠ 0)
    (hb : Algebra.trdeg k (adjoin k (Set.range z)) ≤ #I)
    (hg : adjoin k (Set.range A ∪ Set.range z) = ⊤) :
    Algebra.trdeg k M ≤ #(I × J) := by
  let E := adjoin k (Set.range z)
  have he : Algebra.trdeg E M ≤ #(I × {l : J // l ≠ j}) := by
    have hu := trdeg_generators E (offColumn A j)
    rw [h.free_generate hj hg] at hu
    rwa [← (IntermediateField.topEquiv (F:=E) (E:=M)).trdeg_eq]
  rw [← trdeg_add_eq k E (A:=M)]
  exact (add_le_add hb he).trans (column_card I j)

theorem Meets.finite [Finite U] (h : Meets H A z) (hj : aeval z (H j) ≠ 0)
    (hi : AlgebraicIndependent k A) (hr : Algebra.trdeg k (adjoin k (Set.range z)) ≤ #I) :
    FiniteDimensional (cutBase k A) (fullPoint k A z) := by
  let L := cutBase k A
  let N := fullPoint k A z
  let y := innerPoint L z
  let e : N →ₐ[k] M := (N.restrictScalars k).val
  have hn : aeval y (H j) ≠ 0 := by
    intro he
    have hu := comp_aeval_apply y e (H j)
    rw [he,map_zero] at hu
    exact hj hu.symm
  have hd : Algebra.trdeg k (adjoin k (Set.range y)) ≤ #I := by
    rw [((adjoin k _).equivMap e).trdeg_eq,adjoin_map,← Set.range_comp]
    exact hr
  have ht : Algebra.trdeg k N ≤ #(I × J) :=
    h.internal.upper hn hd (full_generation k A z)
  have hb : Algebra.trdeg k L = #(I × J) := independent_trdeg hi
  letI : Algebra.IsAlgebraic L N := by
    rw [← trdeg_eq_zero_iff]
    by_contra hn
    have hh := add_le_add (le_refl (Algebra.trdeg k L)) (Cardinal.one_le_iff_ne_zero.mpr hn)
    rw [trdeg_add_eq] at hh
    have hf := hh.trans ht
    rw [hb,Cardinal.mk_fintype] at hf
    exact Nat.not_succ_le_self (Fintype.card (I × J)) (by exact_mod_cast hf)
  exact finite_of_fg_of_isAlgebraic (top_fg (fg_adjoin_of_finite (Set.finite_range z)))

end Septic.CurveIndex
