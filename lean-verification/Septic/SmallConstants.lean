import Septic.BaseFour
import Septic.AlgebraicTransport

/-! Записка 44, §9. Удаляем четыре элемента из базиса
трансцендентности и замыкаем оставшееся поле алгебраически. -/
namespace Septic
open IntermediateField
variable {k ι : Type} [Field k] [Algebra ℚ k]

theorem remove_four {b : ι → k} (hb : IsTranscendenceBasis ℚ b) (e : Fin 4 ↪ ι) :
    let D := adjoin ℚ (b '' (Set.range e)ᶜ)
    IsTranscendenceBasis (algebraicClosure D k) (b ∘ e) := by
  intro D
  let F := algebraicClosure D k
  let v := b ∘ e
  have hv : AlgebraicIndependent D v := by
    apply IntermediateField.algebraicIndependent_adjoin_iff.mpr
    have hh := (AlgebraicIndependent.iff_adjoin_image_compl (Set.range e)).mp hb.1
    let j (i : Fin 4) : Set.range e := ⟨e i,Set.mem_range_self i⟩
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

theorem small_constants [IsAlgClosed k] (h : 4 ≤ Algebra.trdeg ℚ k) :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra F k) (v : Fin 4 → k),
      IsTranscendenceBasis F v := by
  obtain ⟨s,hb⟩ := exists_isTranscendenceBasis ℚ k
  have hh : Cardinal.mk (Fin 4) ≤ Cardinal.mk s := by
    rw [hb.cardinalMk_eq_trdeg,Cardinal.mk_fin]
    exact h
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hh
  let D := adjoin ℚ (Subtype.val '' (Set.range e)ᶜ)
  exact ⟨algebraicClosure D k,inferInstance,(algebraicClosure.isAlgClosure D k).isAlgClosed,
    inferInstance,_,remove_four hb e⟩

end Septic
