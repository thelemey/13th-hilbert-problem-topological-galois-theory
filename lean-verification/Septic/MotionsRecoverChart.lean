import Septic.MotionsInterpolation

/-! Записка 61. §6. Аффинный класс и моническая подстановка с нулевым свободным членом определяют одно и то же относительное поле. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {L E : Type} [Field L] [Field E] [Algebra L E] {n : ℕ} {P : E[X]}
    {x : Fin n → E} {i j : Fin n}

theorem recover_chart {T : IntermediateField L E} (hi : Function.Injective x)
    (hx : ∀ i, x i ∈ T) (hp : 0 < P.natDegree) (hl : P.natDegree < n)
    (hm : P.Monic) (hc : P.coeff 0 = 0) (hj : values x P j ≠ values x P i)
    (hy : ∀ u, normed (values x P) i j u ∈ T) (l : ℕ) : P.coeff l ∈ T := by
  let B := normalize x P i j
  have hh (r : ℕ) : B.coeff r ∈ T := by
    apply coeff_from_values hi hx (by unfold B; rwa [normalize_degree hj])
    intro u
    change values x B u ∈ T
    unfold B
    rw [normalize_values]
    exact hy u
  let s := (values x P j - values x P i)⁻¹
  have hn : s ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hj)
  have he (r : ℕ) (hr : r ≠ 0) : B.coeff r = s * P.coeff r := by
    unfold B normalize
    rw [coeff_C_mul,coeff_sub,coeff_C,if_neg hr,sub_zero]
  have hs : s ∈ T := by
    have hu := hh P.natDegree
    rwa [he _ hp.ne',hm.coeff_natDegree,mul_one] at hu
  by_cases hz : l = 0
  · rw [hz,hc];exact zero_mem _
  have ht := T.div_mem (hh l) hs
  rwa [he _ hz,mul_div_cancel_left₀ _ hn] at ht

theorem chart_field {a : Fin n → L} (hi : Function.Injective a)
    (hp : 0 < P.natDegree) (hl : P.natDegree < n) (hm : P.Monic) (hc : P.coeff 0 = 0)
    (hj : values (algebraMap L E ∘ a) P j ≠ values (algebraMap L E ∘ a) P i) :
    adjoin L (Set.range (normed (values (algebraMap L E ∘ a) P) i j)) =
      adjoin L (Set.range P.coeff) := by
  let T := adjoin L (Set.range P.coeff)
  apply le_antisymm
  · refine (normed_le L _ i j).trans (adjoin_le_iff.mpr ?_)
    rintro _ ⟨u,rfl⟩
    rw [values,eval_eq_sum_range]
    refine T.sum_mem fun r _ => T.mul_mem (subset_adjoin L _ (Set.mem_range_self r)) ?_
    exact pow_mem (T.algebraMap_mem _) _
  apply adjoin_le_iff.mpr
  rintro _ ⟨l,rfl⟩
  exact recover_chart ((algebraMap L E).injective.comp hi) (fun u => adjoin.algebraMap_mem _ _ _)
    hp hl hm hc hj (fun u => subset_adjoin L _ (Set.mem_range_self _)) l

end Septic.Motions
