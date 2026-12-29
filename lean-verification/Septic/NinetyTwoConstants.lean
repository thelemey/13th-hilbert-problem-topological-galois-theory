import Septic.SmallConstants

/-! Записка 52. Два свободных элемента базиса вне заданного конечного множества. -/
namespace Septic.Ninety
open IntermediateField
variable {k ι : Type} [Field k] [Algebra ℚ k]

theorem remove_two {b : ι → k} (hb : IsTranscendenceBasis ℚ b) (e : Fin 2 ↪ ι) :
    let D := adjoin ℚ (b '' (Set.range e)ᶜ)
    IsTranscendenceBasis (algebraicClosure D k) (b ∘ e) := by
  intro D
  let F := algebraicClosure D k
  let v := b ∘ e
  have hv : AlgebraicIndependent D v := by
    apply IntermediateField.algebraicIndependent_adjoin_iff.mpr
    have hh := (AlgebraicIndependent.iff_adjoin_image_compl (Set.range e)).mp hb.1
    let j (i : Fin 2) : Set.range e := ⟨e i,Set.mem_range_self i⟩
    have hj : Function.Injective j := fun _ _ he => e.injective (congrArg Subtype.val he)
    exact hh.2.comp j hj
  have hi := hv.extendScalars F
  apply hi.isTranscendenceBasis_iff_isAlgebraic.mpr
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  let L := adjoin F (Set.range v)
  have he {a : k} (ha : a ∈ D) : a ∈ L :=
    L.algebraMap_mem (algebraMap D F (⟨a,ha⟩ : D))
  letI : Algebra.IsAlgebraic (adjoin ℚ (Set.range b)) k := hb.isAlgebraic_field
  refine ⟨fun a => algebraic_adjoin_of (fun z => algebraic_mem_of (he (D.algebraMap_mem z)))
    ?_ (Algebra.IsAlgebraic.isAlgebraic (R := adjoin ℚ (Set.range b)) a)⟩
  rintro _ ⟨i,rfl⟩
  apply algebraic_mem_of
  by_cases hm : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hm
    exact subset_adjoin F _ (Set.mem_range_self j)
  · exact he (subset_adjoin ℚ _ (Set.mem_image_of_mem b hm))


theorem avoid_finite {P : Type} [Infinite ι] {y : ι → P} (hy : Function.Injective y)
    {t : Set P} (ht : t.Finite) :
    ∃ e : Fin 2 ↪ ι, ∀ i, y (e i) ∉ t := by
  let S := (y ⁻¹' t)ᶜ
  letI : Infinite S := Set.infinite_coe_iff.mpr (ht.preimage hy.injOn).infinite_compl
  let f : Fin 2 ↪ S := (⟨Fin.val,Fin.val_injective⟩ : Fin 2 ↪ ℕ).trans (Infinite.natEmbedding S)
  exact ⟨⟨fun i => (f i).val,fun _ _ h => f.injective (Subtype.ext h)⟩,fun i => (f i).property⟩

theorem independent_complement {ι : Type} {v : ι → k}
    (hv : AlgebraicIndependent ℚ v) (e : Fin 2 ↪ ι) :
    AlgebraicIndependent (adjoin ℚ (v '' (Set.range e)ᶜ)) (v ∘ e) := by
  apply IntermediateField.algebraicIndependent_adjoin_iff.mpr
  have hh := (AlgebraicIndependent.iff_adjoin_image_compl (Set.range e)).mp hv
  let j (i : Fin 2) : Set.range e := ⟨e i,Set.mem_range_self i⟩
  have hj : Function.Injective j := fun _ _ he => e.injective (congrArg Subtype.val he)
  exact hh.2.comp j hj

end Septic.Ninety
