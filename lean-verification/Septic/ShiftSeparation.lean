import Septic.ShiftProducts
import Septic.Compression

/-! Записка 43, лемма 3. Разные сдвиги константами дают
непересекающиеся наборы нулей благодаря двойной транзитивности. -/
namespace Septic
open MulAction IntermediateField
open scoped IntermediateField

variable {k M : Type} [Field k] [Field M] [Algebra k M] {t : Label → M}

theorem shift_separation [CharZero M] (r : Realizes k t) (hi : Function.Injective t)
    {a b : k} (hn : a ≠ b) (i j : Label) :
    t i - algebraMap k M a ≠ t j - algebraMap k M b := by
  intro he
  by_cases hij : i = j
  · rw [hij] at he
    exact hn ((algebraMap k M).injective (sub_right_inj.mp he))
  have ht : IsMultiplyPretransitive A7 Label 2 := by
    letI := AlternatingGroup.isMultiplyPretransitive Label
    exact isMultiplyPretransitive_of_le (n := Nat.card Label - 2)
      (by simp [Label]) (Nat.sub_le _ _)
  obtain ⟨g,hg,hg'⟩ := is_two_pretransitive_iff.mp ht hij (Ne.symm hij)
  obtain ⟨σ,hσ⟩ := r g
  have he' := congrArg σ he
  rw [map_sub,map_sub,σ.commutes,σ.commutes,hσ,hσ,hg,hg'] at he'
  apply sub_ne_zero.mpr (hi.ne hij)
  apply (mul_eq_zero.mp _).resolve_left (two_ne_zero : (2:M) ≠ 0)
  linear_combination he - he'

noncomputable def translated (D : IntermediateField k M) (ht : ∀ i, t i ∈ D)
    (a : k) (i : Label) : D := (⟨t i,ht i⟩ : D) - algebraMap k D a

theorem translated_injective (D : IntermediateField k M) (ht : ∀ i, t i ∈ D)
    (hi : Function.Injective t) (a : k) : Function.Injective (translated D ht a) := by
  intro i j h
  exact hi (congrArg D.val (sub_left_inj.mp h))

theorem translated_eval (D : IntermediateField k M) (ht : ∀ i, t i ∈ D)
    (a : k) (p : M) (s : Finset Label) :
    algebraMap D⟮p⟯ M (shiftProduct p (translated D ht a) s) =
      ∏ i ∈ s, (t i - (p + algebraMap k M a)) := by
  rw [shiftProduct,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change t i - algebraMap k M a - p = _
  ring

end Septic
