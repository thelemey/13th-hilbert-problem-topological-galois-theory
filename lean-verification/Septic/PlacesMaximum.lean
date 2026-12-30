import Septic.HasseResidueIndependent

/-! Записка 59. §5. У независимых вычетов значение суммы равно максимальному значению коэффициента. -/
namespace Septic.Places
open Finset HasseWitt IsLocalRing
open scoped Classical
variable {H M Ω ι : Type} [Field H] [Field M] [Field Ω] [Algebra H Ω]
    {V : ValuationSubring Ω} [Algebra M (Resid V)] [Fintype ι]
    {u : ι → Ω} {z : ι → Resid V}

theorem maximal_coefficient (h : BaseResidue H M V) (hu : ∀ i, Reduces V (u i) (z i))
    (hz : LinearIndependent M z) (f : ι → H) (hf : ∃ i, f i ≠ 0) :
    ∃ i, V.valuation (∑ j, f j • u j) = V.valuation (algebraMap H Ω (f i)) ∧
      ∀ j, V.valuation (algebraMap H Ω (f j)) ≤ V.valuation (algebraMap H Ω (f i)) := by
  obtain ⟨i,g,hi,hn,hr,ht⟩ := h.leading hu hz f hf
  have hp : 0 < V.valuation (algebraMap H Ω (f i)) :=
    lt_of_le_of_ne zero_le' ((map_ne_zero _).mpr ((map_ne_zero _).mpr hi)).symm
  refine ⟨i,?_,?_⟩
  · obtain ⟨a,ha,he⟩ := hr
    have hh := (V.valuation_eq_one_iff a).mp ((residue_ne_zero_iff_isUnit a).mp
      (fun he' => hn (he.symm.trans he')))
    change V.valuation (V.subtype a) = 1 at hh
    rwa [ha,map_div₀,div_eq_one_iff_eq hp.ne'] at hh
  intro j
  obtain ⟨b,hb,_⟩ := ht j
  have he := V.valuation_le_one b
  change V.valuation (V.subtype b) ≤ 1 at he
  rwa [hb,map_div₀,map_div₀,div_le_one₀ hp] at he

theorem maximal_sum (h : BaseResidue H M V) (hu : ∀ i, Reduces V (u i) (z i))
    (hz : LinearIndependent M z) (f : ι → H) :
    V.valuation (∑ j, f j • u j) = univ.sup (fun i => V.valuation (algebraMap H Ω (f i))) := by
  by_cases hf : ∃ i, f i ≠ 0
  · obtain ⟨i,he,hm⟩ := maximal_coefficient h hu hz f hf
    rw [he]
    exact (le_sup (f:=fun i => V.valuation (algebraMap H Ω (f i))) (mem_univ i)).antisymm
      (Finset.sup_le fun j _ => hm j)
  push_neg at hf
  simp only [hf,zero_smul,sum_const_zero,map_zero]
  exact le_antisymm zero_le' (Finset.sup_le fun _ _ => le_rfl)

end Septic.Places
