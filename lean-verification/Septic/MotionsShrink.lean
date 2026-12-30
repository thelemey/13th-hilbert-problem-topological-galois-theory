import Septic.MotionsGenerated

/-! Записка 61. §6. Возврат из поля вычетов к полю, порождённому коэффициентами, с сохранением ранга и действия. -/
namespace Septic.Motions
open IntermediateField Polynomial Cardinal
open scoped Classical IntermediateField
variable {k L E G : Type} [Field k] [Field L] [Field E] [Group G]
    [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
    {ρ : G →* (E ≃ₐ[k] E)} {σ : G →* (L ≃ₐ[k] L)} {P : E[X]}
    {n m : ℕ} {x : Fin n → L} {i j : Fin n} {f : L[X]}

theorem mapped_chart {R : Type} [Field R] [Algebra k R] (e : E →ₐ[k] R)
    (y : Fin n → E) (i j : Fin n) : affRank k (e ∘ y) i j = affRank k y i j := by
  have he : normed (e ∘ y) i j = e ∘ normed y i j := by
    funext l
    simp only [normed,Function.comp_apply,map_div₀,map_sub]
  unfold affRank rank
  rw [he,Set.range_comp,← adjoin_map,((adjoin k _).equivMap e).trdeg_eq]

set_option maxHeartbeats 600000 in
theorem shrink (hm : P.Monic) (hc : P.coeff 0 = 0)
    (hj : values (algebraMap L E ∘ x) P j ≠ values (algebraMap L E ∘ x) P i)
    (hρ : ∀ s l, ρ s (algebraMap L E l) = algebraMap L E (σ s l))
    (hf : ∀ s, P.map (ρ s).toRingEquiv.toRingHom = P) :
    let D := adjoin L (Set.range P.coeff)
    ∃ (τ : G →* (D ≃ₐ[k] D)) (Q : D[X]),
      Q.Monic ∧ Q.natDegree = P.natDegree ∧ Q.coeff 0 = 0 ∧
      (∀ s l, τ s (algebraMap L D l) = algebraMap L D (σ s l)) ∧
      (∀ s, Q.map (τ s).toRingEquiv.toRingHom = Q) ∧ adjoin L (Set.range Q.coeff) = ⊤ ∧
      values (algebraMap L D ∘ x) Q j ≠ values (algebraMap L D ∘ x) Q i ∧
      affRank k (values (algebraMap L D ∘ x) Q) i j =
        affRank k (values (algebraMap L E ∘ x) P) i j := by
  intro D
  obtain ⟨τ,hτ,he⟩ := generated_action hρ hf
  let e := algebraMap D E
  have hh : P ∈ lifts e := (lifts_iff_coeff_lifts _).mpr
    (fun l => ⟨⟨_,subset_adjoin L _ (Set.mem_range_self l)⟩,rfl⟩)
  obtain ⟨Q,hq⟩ := (lifts_iff_set_range _).mp hh
  have hm' := e.injective.monic_map_iff.mpr (show (Q.map e).Monic from hq.symm ▸ hm)
  have he' (l) : e (Q.coeff l) = P.coeff l := by rw [← hq,coeff_map]
  let u := (D.restrictScalars k).val
  have hy : values (algebraMap L E ∘ x) P = u ∘ values (algebraMap L D ∘ x) Q := by
    funext l
    rw [← hq,values,Function.comp_apply,IsScalarTower.algebraMap_apply L D E,eval_map,
      eval₂_at_apply]
    rfl
  rw [hy] at hj ⊢
  refine ⟨τ,Q,hm',by rw [← hq,hm'.natDegree_map],e.injective (by rw [he',hc,map_zero]),
    hτ,fixed_coeff_iff.mpr ?_,?_,fun h => hj (congrArg u h),(mapped_chart u _ i j).symm⟩
  · intro s l
    apply e.injective
    refine (he s _).trans ?_
    change ρ s (e (Q.coeff l)) = e (Q.coeff l)
    rw [he',fixed_coeff_iff.mp hf]
  apply lift_injective D
  rw [lift_adjoin,lift_top]
  have hr : Subtype.val '' Set.range Q.coeff = Set.range P.coeff := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext he')
  rw [hr]

end Septic.Motions
