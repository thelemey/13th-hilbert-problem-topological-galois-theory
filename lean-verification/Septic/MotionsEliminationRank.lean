import Septic.MotionsMatrixOffColumn
import Septic.MotionsIncidenceField

/-! Записка 61. §6. Верхняя оценка ранга после восстановления столбца матрицы. -/
namespace Septic.Motions
open Finset IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k M I J U V : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A : I × J → M} {p : J} {y : U → M} {x : V → M} {v : J → M}

set_option maxHeartbeats 650000 in
theorem rank_tower_le [Fintype U] [Fintype V] {W : Type} [Fintype W]
    (ha : AlgebraicIndependent k x) (t : W → M)
    (ht : Set.range x ⊆ adjoin (adjoin k (Set.range y)) (Set.range t)) :
    Fintype.card V + rank (adjoin k (Set.range x)) y ≤ rank k y + Fintype.card W := by
  let X := adjoin k (Set.range x)
  let Y := adjoin k (Set.range y)
  let R := adjoin X (Set.range y)
  let T := adjoin Y (Set.range t)
  have he : R.restrictScalars k ≤ T.restrictScalars k := by
    unfold R
    rw [restrictScalars_adjoin_eq_sup]
    refine sup_le (adjoin_le_iff.mpr ht) ?_
    unfold T
    rw [restrictScalars_adjoin_eq_sup]
    exact le_sup_left
  letI : FaithfulSMul X R := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap X R).injective
  letI : FaithfulSMul Y T := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap Y T).injective
  have hh : Algebra.trdeg k X + Algebra.trdeg X R ≤ Algebra.trdeg k Y + #W := by
    rw [trdeg_add_eq k X]
    have hu := add_le_add (le_refl (Algebra.trdeg k Y)) (trdeg_generators Y t)
    rw [trdeg_add_eq k Y] at hu
    exact (trdeg_le_of_injective (inclusion he) (inclusion he).injective).trans hu
  have hr : Algebra.trdeg X R = (rank X y : Cardinal) := (cast_rank _ _).symm
  have hy : Algebra.trdeg k Y = (rank k y : Cardinal) := (cast_rank _ _).symm
  have hx : Algebra.trdeg k X = #V := independent_trdeg ha
  rw [hr,hy,hx,mk_fintype,mk_fintype] at hh
  exact_mod_cast hh

omit [Fintype I] in
theorem recover_from_ratios (hp : v p ≠ 0)
    (hc : ∀ i, ∑ j, A (i,j)*v j = 0)
    (hv : ∀ j, v j / v p ∈ adjoin k (Set.range y)) :
    Set.range A ⊆ adjoin (adjoin k (Set.range y)) (Set.range (offColumn A p)) := by
  let D := adjoin k (Set.range y)
  let R := adjoin D (Set.range (offColumn A p))
  have ha (i : I) (j : J) (hj : j ≠ p) : A (i,j) ∈ R :=
    subset_adjoin D _ ⟨(i,⟨j,hj⟩),rfl⟩
  rintro _ ⟨⟨i,j⟩,rfl⟩
  by_cases hj : j = p
  · subst j
    have hh : ∑ j, A (i,j)*(v j / v p) = 0 := by
      simp only [div_eq_mul_inv,← mul_assoc,← sum_mul,hc,zero_mul]
    rw [← add_sum_erase _ _ (mem_univ p),div_self hp,mul_one] at hh
    rw [eq_neg_of_add_eq_zero_left hh]
    exact R.neg_mem (R.sum_mem fun j hmem =>
      R.mul_mem (ha i j (mem_erase.mp hmem).1) (R.algebraMap_mem (⟨_,hv j⟩ : D)))
  exact ha i j hj

end Septic.Motions
