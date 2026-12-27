import Septic.DifferentialRank

/-! Записка 41, лемма 2. Формула (3) и выбор сдвига, увеличивающего
ранг, среди элементов фиксированного базиса трансцендентности. -/
namespace Septic
open Module Submodule
open scoped KaehlerDifferential

variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}

theorem rank_add_line {V : Type} [AddCommGroup V] [Module M V]
    {U : Submodule M V} [FiniteDimensional M U] {v : V} (hv : v ∉ U) :
    finrank M (U ⊔ M ∙ v : Submodule M V) = finrank M U + 1 := by
  have hn : v ≠ 0 := by rintro rfl; exact hv U.zero_mem
  have hh := U.finrank_sup_add_finrank_inf_eq (M ∙ v)
  rw [(disjoint_span_singleton_of_notMem hv).eq_bot,finrank_bot,add_zero,
    finrank_span_singleton hn] at hh
  exact hh

variable [CharZero M]

theorem diffSpan_shift (k : Type) [Field k] [Algebra k M] (hy : ∑ i, y i = 0) (t : M) :
    diffSpan k (fun i => y i + t) = diffSpan k y ⊔ M ∙ KaehlerDifferential.D k M t := by
  let D := KaehlerDifferential.D k M
  let S := diffSpan k (fun i => y i + t)
  have he (i : Label) : D (y i) + D t ∈ S := by
    rw [← map_add]
    exact diff_mem k (fun i => y i + t) i
  have ht : D t ∈ S := by
    have hh := S.sum_mem (t := Finset.univ) (fun i _ => he i)
    rw [Finset.sum_add_distrib,← map_sum,hy,map_zero,zero_add,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul M] at hh
    exact (S.smul_mem_iff (Nat.cast_ne_zero.mpr (by decide : (7 : ℕ) ≠ 0))).mp hh
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [Function.comp_apply,map_add]
    exact add_mem (mem_sup_left (diff_mem k y i)) (mem_sup_right (mem_span_singleton_self _))
  · apply sup_le _ ((span_singleton_le_iff_mem _ _).mpr ht)
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    simpa only [add_sub_cancel_right] using S.sub_mem (he i) ht

theorem missing_coordinate {x : Fin 3 → M} (hx : IsTranscendenceBasis k x)
    (hy : diffRank k y < 3) : ∃ i, KaehlerDifferential.D k M (x i) ∉ diffSpan k y := by
  by_contra! h
  have he : diffSpan k y = ⊤ := by
    apply top_le_iff.mp
    rw [← differentials_span hx]
    exact span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
  obtain ⟨b,_⟩ := differential_basis hx
  rw [diffRank,he,finrank_top,finrank_eq_card_basis b,Fintype.card_fin] at hy
  exact lt_irrefl _ hy

theorem increase_shift {x : Fin 3 → M} (hx : IsTranscendenceBasis k x)
    (hz : ∑ i, y i = 0) (hr : diffRank k y = 2) :
    ∃ i, diffRank k (fun j => y j + x i) = 3 := by
  obtain ⟨i,hi⟩ := missing_coordinate hx (show diffRank k y < 3 by omega)
  refine ⟨i,?_⟩
  rw [diffRank,diffSpan_shift k hz,rank_add_line hi]
  exact congrArg (· + 1) hr

end Septic
