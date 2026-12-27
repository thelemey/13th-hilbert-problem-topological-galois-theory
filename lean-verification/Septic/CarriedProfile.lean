import Septic.SignOrbits

/-! Записка 45. Отношение одинаковых знаков вне отмеченной
метки определяет меньшую часть однозначно, с точностью до обращения
в единственном случае 3+3. -/
namespace Septic
open Finset
variable {g : A7} {d e : SignProfile} {A : Finset Label}

theorem shift_labels_mem (g : A7) (i : Label) (A : Finset Label) :
    g • i ∈ shiftLabels g A ↔ i ∈ A :=
  by
    unfold shiftLabels
    rw [mem_image]
    exact ⟨fun ⟨j,hj,he⟩ => (MulAction.injective g he) ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩

theorem profile_parts (hc : A.card ≤ 3) (hm : ∀ i, e.mark = some i → i ∉ A)
    (h : ∀ i j, e.mark ≠ some i → e.mark ≠ some j →
      ((i ∈ A ↔ j ∈ A) ↔ (i ∈ e.A ↔ j ∈ e.A))) :
    e.A.card = A.card ∧
    (A = e.A ∨ ∃ i, e.mark = some i ∧ A.card = 3 ∧ A = e.Aᶜ.erase i) := by
  by_cases he : A = e.A
  · exact ⟨congrArg card he.symm,.inl he⟩
  have hn : ∃ i, ¬ (i ∈ A ↔ i ∈ e.A) := by
    by_contra! hh
    exact he (Finset.ext hh)
  obtain ⟨i,hi⟩ := hn
  have hx : e.mark ≠ some i := fun hh =>
    hi (iff_of_false (hm _ hh) (e.outside _ hh))
  have hs (j : Label) (hj : e.mark ≠ some j) : j ∈ A ↔ j ∉ e.A := by
    have hh := h i j hx hj
    tauto
  have hh := e.small
  cases ho : e.mark with
  | none =>
    have he' : A = e.Aᶜ := by
      ext j
      rw [mem_compl]
      exact hs j (by simp [ho])
    rw [he',card_compl,show Fintype.card Label = 7 by decide] at hc
    omega
  | some l =>
    have he' : A = e.Aᶜ.erase l := by
      ext j
      by_cases hj : j = l
      · subst j
        simp [hm l ho]
      rw [mem_erase,mem_compl,and_iff_right hj]
      exact hs j (by simp [ho,Ne.symm hj])
    have hn' := mem_compl.mpr (e.outside l ho)
    have hk : A.card = 7 - e.A.card - 1 := by
      rw [he',card_erase_of_mem hn',card_compl]
      rfl
    exact ⟨by omega,.inr ⟨l,rfl,by omega,he'⟩⟩

theorem SignProfile.carried_of_same
    (hm : ∀ i, d.mark = some i ↔ e.mark = some (g • i))
    (h : ∀ i j, d.mark ≠ some i → d.mark ≠ some j →
      ((i ∈ d.A ↔ j ∈ d.A) ↔ (g • i ∈ e.A ↔ g • j ∈ e.A))) :
    d.Carried e g := by
  constructor
  · cases hd : d.mark with
    | some i => exact (hm i).mp hd
    | none =>
      cases he : e.mark with
      | none => rfl
      | some j =>
        obtain ⟨i,rfl⟩ := MulAction.surjective g j
        have hn := (hm i).mpr he
        simp [hd] at hn
  have hc : (shiftLabels g d.A).card = d.A.card :=
    card_image_of_injective _ (MulAction.injective g)
  rw [← hc]
  apply profile_parts (hc.symm ▸ d.small)
  · intro j hj
    obtain ⟨i,rfl⟩ := MulAction.surjective g j
    rw [shift_labels_mem]
    exact d.outside i ((hm i).mpr hj)
  · intro i j
    obtain ⟨a,rfl⟩ := MulAction.surjective g i
    obtain ⟨b,rfl⟩ := MulAction.surjective g j
    rw [shift_labels_mem,shift_labels_mem]
    exact fun ha hb => h a b (mt (hm a).mp ha) (mt (hm b).mp hb)

end Septic
