import Septic.SplitTensor
import Septic.LogTest

/-! Записка 48. Расширение скаляров для подпространств поля
одного корня. Ранг исходного пространства сохраняется. -/
namespace Septic
open Module
open scoped TensorProduct
variable {E A M : Type} [Field E] [Field A] [Field M] [Algebra E A] [Algebra E M]
    (σ : Label ↪ (A →ₐ[E] M))

def slots (a : A) (i : Label) : M := σ i a

noncomputable def splitSpan (W : Submodule E A) : Submodule M (Label → M) :=
  Submodule.span M (slots σ '' (W : Set A))

theorem slots_mem {W : Submodule E A} {a : A} (h : a ∈ W) :
    slots σ a ∈ splitSpan σ W := Submodule.subset_span ⟨_,h,rfl⟩

theorem splitSpan_le {W : Submodule E A} {S : Submodule M (Label → M)} :
    splitSpan σ W ≤ S ↔ ∀ a ∈ W, slots σ a ∈ S := by
  rw [splitSpan,Submodule.span_le,Set.image_subset_iff]
  rfl

theorem splitSpan_range (W : Submodule E A) :
    splitSpan σ W = LinearMap.range
      ((tensorCoordinates σ).toLinearMap.comp (W.subtype.baseChange M)) := by
  rw [LinearMap.range_comp,← Submodule.baseChange,Submodule.baseChange_eq_span,Submodule.map_span]
  unfold splitSpan
  apply congrArg (Submodule.span M)
  ext w
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨_,⟨a,ha,rfl⟩,?_⟩
    funext i
    exact one_mul (σ i a)
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨a,ha,funext fun i => (one_mul (σ i a)).symm⟩

theorem splitSpan_rank [FiniteDimensional E A] (hd : finrank E A = 7) (W : Submodule E A) :
    finrank M (splitSpan σ W) = finrank E W := by
  have he : finrank M (M ⊗[E] A) = finrank M (Label → M) := by
    rw [finrank_baseChange,finrank_pi,Fintype.card_fin,hd]
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (tensorCoordinates σ).toLinearMap) he).mpr (tensorCoordinates_surjective σ)
  obtain ⟨g,hg⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  have hl : Function.LeftInverse (g.baseChange M) (W.subtype.baseChange M) := by
    intro x
    change ((g.baseChange M).comp (W.subtype.baseChange M)) x = x
    rw [← LinearMap.baseChange_comp,hg,LinearMap.baseChange_id]; rfl
  have hinj : Function.Injective
      ((tensorCoordinates σ).toLinearMap.comp (W.subtype.baseChange M)) :=
    fun _ _ he => hl.injective (hi he)
  rw [splitSpan_range,LinearMap.finrank_range_of_inj hinj,finrank_baseChange]

end Septic
