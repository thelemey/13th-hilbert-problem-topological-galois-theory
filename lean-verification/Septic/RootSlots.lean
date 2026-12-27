import Septic.ElementTest
import Septic.RankOne

/-! Записка 48. Семь вложений поля одного корня. Индексы определены
по образу порождающего. Все семь столбцов элемента преобразуются
по заданному действию группы. -/
namespace Septic
open Module IntermediateField
open scoped IntermediateField
variable {E M : Type} [Field E] [Field M] [Algebra E M] {x : Label → M}
    (π : A7 ≃* (M ≃ₐ[E] M))

def rootAt (E : Type) [Field E] [Algebra E M] (t : M) : E⟮t⟯ :=
  ⟨t,mem_adjoin_simple_self E t⟩

theorem slots_of_labels (hp : PermutesSeven π x) (hi : Function.Injective x) (i : Label) :
    ∃ σ : Label ↪ (E⟮x i⟯ →ₐ[E] M), slots σ (rootAt E (x i)) = x := by
  choose g hg using moveLabel i
  let f (j : Label) := (π (g j)).toAlgHom.comp E⟮x i⟯.val
  have he (j) : f j (rootAt E (x i)) = x j := (hp (g j) i).trans (congrArg x (hg j))
  have hf : Function.Injective f := by
    intro j l h
    apply hi
    rw [← he j,← he l,h]
  exact ⟨⟨f,hf⟩,funext he⟩

theorem slots_permute (hp : PermutesSeven π x) {i : Label}
    (σ : Label ↪ (E⟮x i⟯ →ₐ[E] M)) (he : slots σ (rootAt E (x i)) = x)
    (u : E⟮x i⟯) : PermutesSeven π (slots σ u) := by
  intro g j
  have hh : (π g).toAlgHom.comp (σ j) = σ (g • j) := by
    apply adjoin_algHom_ext E
    rintro a (rfl : a = x i)
    change π g (slots σ (rootAt E (x i)) j) = slots σ (rootAt E (x i)) (g • j)
    rw [he,hp]
  exact DFunLike.congr_fun hh u

end Septic
