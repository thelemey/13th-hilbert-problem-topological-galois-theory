import Septic.MotionsParameterBase

/-! Записка 61. §6. Выделение относительного базиса трансцендентности среди размеченных значений и точная формула сложения рангов. -/
namespace Septic.Motions
open Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]
    [Algebra L E] [IsScalarTower k L E] {n m : ℕ} {f : L[X]} {P : E[X]}
    {ι : Type} {v : ι → E} {x : Fin n → L} {i j : Fin n}

open scoped IntermediateField.algebraAdjoinAdjoin
variable {y : Fin n → E}

theorem extract_parameters [Algebra.IsAlgebraic (adjoin L (Set.range y)) E] :
    ∃ S : Set E, S ⊆ Set.range y ∧ IsTranscendenceBasis L (Subtype.val : S → E) := by
  letI : Algebra.IsAlgebraic (Algebra.adjoin L (Set.range y)) E :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin L (Set.range y)) (adjoin L (Set.range y)) E
  exact exists_isTranscendenceBasis_subset (R:=L) (Set.range y)

theorem rank_parameters (hv : AlgebraicIndependent k v) (hs : Set.range v ⊆ Set.range y) :
    (rank k y : Cardinal) = #ι + (rank (adjoin k (Set.range v)) y : Cardinal) := by
  let T := adjoin k (Set.range v)
  have he : (adjoin T (Set.range y)).restrictScalars k = adjoin k (Set.range y) := by
    unfold T
    rw [adjoin_adjoin_left,Set.union_eq_self_of_subset_left hs]
  rw [cast_rank,cast_rank,← independent_trdeg hv,← he]
  exact (trdeg_add_eq k T (A:=adjoin T (Set.range y))).symm

theorem relative_rank (k L : Type) [Field k] [Field L] [Algebra k L] [Algebra k E]
    [Algebra L E] [IsScalarTower k L E] (y : Fin n → E)
    [Algebra.IsAlgebraic (adjoin L (Set.range y)) E] :
    ∃ (S : Set E) (_ : Finite S), IsTranscendenceBasis L (Subtype.val : S → E) ∧
      (rank k y : Cardinal) = Algebra.trdeg L E +
        (rank (adjoin k (Set.range (Subtype.val : S → E))) y : Cardinal) := by
  obtain ⟨S,hs,hb⟩ := extract_parameters (L:=L) (y:=y)
  have hh : Set.range (Subtype.val : S → E) ⊆ Set.range y := by simpa using hs
  refine ⟨S,Set.finite_coe_iff.mpr ((Set.finite_range y).subset hs),hb,?_⟩
  rw [rank_parameters (hb.1.restrictScalars (algebraMap k L).injective) hh,
    hb.cardinalMk_eq_trdeg]

end Septic.Motions
