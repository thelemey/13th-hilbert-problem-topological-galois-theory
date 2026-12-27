import Septic.CrossAction

/-! Записка 41, лемма 4. Стабилизатор трёх меток транзитивен
на оставшихся четырёх. Выравниваем пропущенную метку, а не
порядок в тройке. Это учитывает чётность перестановок. -/
namespace Septic
open MulAction

def crossSlots : Triple := ⟨![3,4,5],by decide⟩

theorem align_omitted (u : Triple) (hu : ∀ i, 3 ≤ (u i).val) :
    ∃ (g : A7) (f : Equiv.Perm (Fin 3)), g • (0 : Label) = 0 ∧ g • (1 : Label) = 1 ∧
      g • (2 : Label) = 2 ∧ ∀ i, g • u i = crossSlots (f i) := by
  let s : Finset Label := {3,4,5,6}
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ s, j ∉ Finset.univ.image u := by
    by_contra! h
    have hc := Finset.card_le_card (show s ⊆ Finset.univ.image u from h)
    rw [Finset.card_image_of_injective _ u.injective,Finset.card_univ,Fintype.card_fin] at hc
    exact (by decide : ¬ s.card ≤ 3) hc
  have hw : ∀ a ∈ s, Function.Injective (![0,1,2,a] : Fin 4 → Label) := by decide
  let v : Fin 4 ↪ Label := ⟨![0,1,2,j],hw j hj⟩
  let w : Fin 4 ↪ Label := ⟨![0,1,2,6],hw 6 (by decide)⟩
  letI : IsMultiplyPretransitive A7 Label (Nat.card Label - 2) :=
    AlternatingGroup.isMultiplyPretransitive Label
  letI : IsMultiplyPretransitive A7 Label 4 :=
    isMultiplyPretransitive_of_le (n := Nat.card Label - 2)
      (by simp [Label]) (Nat.sub_le _ _)
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq A7 v w
  have he (i : Fin 4) : g • v i = w i := DFunLike.congr_fun hg i
  have hm (i : Fin 3) : ∃ l, g • u i = crossSlots l := by
    have hn (a : Fin 4) (ha : u i ≠ v a) : g • u i ≠ w a :=
      fun h => ha (MulAction.injective g (h.trans (he a).symm))
    have h₀ : g • u i ≠ (0 : Label) := hn 0 (fun ha => (by decide : ¬ 3 ≤ (0 : Label).val) (ha ▸ hu i : 3 ≤ (v 0).val))
    have h₁ : g • u i ≠ (1 : Label) := hn 1 (fun ha => (by decide : ¬ 3 ≤ (1 : Label).val) (ha ▸ hu i : 3 ≤ (v 1).val))
    have h₂ : g • u i ≠ (2 : Label) := hn 2 (fun ha => (by decide : ¬ 3 ≤ (2 : Label).val) (ha ▸ hu i : 3 ≤ (v 2).val))
    have h₆ : g • u i ≠ (6 : Label) := hn 3
      (fun hi => hj' (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩))
    have claim : ∀ a : Label, a ≠ 0 → a ≠ 1 → a ≠ 2 → a ≠ 6 → ∃ l, a = crossSlots l :=
      by decide
    exact claim _ h₀ h₁ h₂ h₆
  choose f hf using hm
  have hi : Function.Injective f := by
    intro i j h
    exact u.injective (MulAction.injective g ((hf i).trans ((congrArg crossSlots h).trans (hf j).symm)))
  exact ⟨g,Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),he 0,he 1,he 2,hf⟩

end Septic
