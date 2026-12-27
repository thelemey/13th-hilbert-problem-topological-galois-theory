import Septic.RadicalStage

/-! Записка 43. Ранги вычисляются в любом общем надполе.
Подкоренные выражения каждого блока лежат в поле размерности два. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {k M Ω ι : Type} [Field k] [Field M] [Field Ω] [Algebra k M] [Algebra k Ω]

theorem generated_rank_map (j : M →ₐ[k] Ω) (t : ι → M) :
    Algebra.trdeg k (adjoin k (Set.range (j ∘ t))) =
      Algebra.trdeg k (adjoin k (Set.range t)) := by
  rw [Set.range_comp,← adjoin_map]
  exact ((adjoin k (Set.range t)).equivMap j).trdeg_eq.symm

theorem crossRank_map (j : M →ₐ[k] Ω) (t : Label → M) :
    crossRank k (j ∘ t) = crossRank k t := by
  have he : normalized (j ∘ t) = j ∘ normalized t := by
    funext i
    simp only [normalized,cross,Function.comp_apply,map_div₀,map_mul,map_sub]
  unfold crossRank crossField
  rw [he,generated_rank_map]

theorem shift_rank_small {t : Label → M} {D : IntermediateField k M}
    (hd : Algebra.trdeg k D = 1) (ht : ∀ i, t i ∈ D)
    {p : M} (hp : Transcendental D p) :
    Algebra.trdeg k (adjoin k (Set.range (fun i => t i - p))) < 3 := by
  let Q := D⟮p⟯.restrictScalars k
  have he : Algebra.trdeg k Q = 2 := by
    letI : FaithfulSMul D D⟮p⟯ :=
      (faithfulSMul_iff_algebraMap_injective D D⟮p⟯).mpr (algebraMap D D⟮p⟯).injective
    change Algebra.trdeg k D⟮p⟯ = 2
    rw [← trdeg_add_eq k D,hd,trdeg_trans_simple hp]
    norm_num
  have hl : adjoin k (Set.range (fun i => t i - p)) ≤ Q := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact D⟮p⟯.sub_mem (D⟮p⟯.algebraMap_mem (⟨t i,ht i⟩ : D)) (mem_adjoin_simple_self D p)
  exact (trdeg_le_of_injective (inclusion hl) (inclusion hl).injective).trans_lt
    (by rw [he]; norm_num)

theorem crossRank_scale {a : M} (ha : a ≠ 0) (t : Label → M) :
    crossRank k (fun i => a*t i) = crossRank k t := by
  simpa [Function.comp_def,fractional] using rank_fractional (k := k) (y := t)
    (A := a) (B := 0) (C := 0) (D := 1) (by simpa) (by simp)

end Septic
