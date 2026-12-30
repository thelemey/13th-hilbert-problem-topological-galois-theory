import Septic.MotionsEliminationRank
import Septic.MotionsSelectRatios

/-! Записка 61. §6. Каждая независимая строка даёт единицу в оценке падения ранга. -/
namespace Septic.Motions
open Finset IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k M I J U V : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A : I × J → M} {p : J} {y : U → M} {x : V → M} {v : J → M}

theorem matrix_rank_drop [Fintype U] (hp : v p ≠ 0)
    (hc : ∀ i, ∑ j, A (i,j)*v j = 0)
    (hv : ∀ j, v j / v p ∈ adjoin k (Set.range y)) (ha : AlgebraicIndependent k A) :
    Fintype.card I + rank (cutBase k A) y ≤ rank k y := by
  have hh := rank_tower_le (y:=y) ha (offColumn A p) (recover_from_ratios hp hc hv)
  have he : Fintype.card {j : J // j ≠ p} + 1 = Fintype.card J := by
    have hu : Fintype.card {j : J // j = p} = 1 := by
      rw [Fintype.card_of_subtype ({p} : Finset J) (fun j => mem_singleton),card_singleton]
    rw [Fintype.card_subtype_compl (fun j => j = p),hu,Nat.sub_add_cancel]
    exact Fintype.card_pos_iff.mpr ⟨p⟩
  rw [Fintype.card_prod,Fintype.card_prod,← he,mul_add,mul_one] at hh
  unfold cutBase
  omega

theorem rank_of_independent [Fintype U] {W : Type} [Fintype W] {w : W → M}
    (hi : AlgebraicIndependent k w) (hs : Set.range w ⊆ Set.range y) :
    Fintype.card W ≤ rank k y := by
  let X := adjoin k (Set.range w)
  let Y := adjoin k (Set.range y)
  have hl : X ≤ Y := adjoin.mono k _ _ hs
  have hh := trdeg_le_of_injective (inclusion hl) (inclusion hl).injective
  unfold X Y at hh
  rw [independent_trdeg hi,mk_fintype,← cast_rank,Nat.cast_le] at hh
  exact hh

theorem rank_restrict [Fintype U] {K : Type} [Field K] [Algebra k K] [Algebra K M]
    [IsScalarTower k K M] (y : U → M) : rank K y ≤ rank k y := by
  have he : #(Fin (rank K y)) ≤ Algebra.trdeg K (adjoin K (Set.range y)) := by
    rw [mk_fin,cast_rank]
  obtain ⟨w,hw⟩ := select_coordinates he
  have ht := rank_of_independent (y:=y) (hw.restrictScalars (algebraMap k K).injective)
    (Set.range_comp_subset_range _ _)
  rwa [Fintype.card_fin] at ht

end Septic.Motions
