import Septic.SignLimit

/-! Записка 45. Из уравнений квадратов над полем вычетов
восстанавливаются масштаб и разбиение с меньшей частью размера ≤ 3. -/
namespace Septic
open Finset
variable {F : Type} [Field F] {u z : Label → F} {a s : F}

omit [Field F] in
theorem choose_mark (hu : Function.Injective u) (a : F) :
    ∃ o : Option Label, ∀ i, o = some i ↔ u i = a := by
  by_cases h : ∃ i, u i = a
  · obtain ⟨i,rfl⟩ := h
    exact ⟨some i,fun j => by simp [hu.eq_iff,eq_comm]⟩
  · push Not at h
    exact ⟨none,fun j => by simp [h j]⟩

theorem choose_sign (hu : Function.Injective u) (hs : s ≠ 0)
    (hz : ∀ i, z i ^ 2 = s*((u i-a)*(u i-a))) :
    ∃ (r : F) (d : SignProfile), r ≠ 0 ∧ s = r^2 ∧
      (∀ i, d.mark = some i ↔ u i = a) ∧ (∀ i, z i = r*signedValue d.A u a i) := by
  classical
  obtain ⟨o,ho⟩ := choose_mark hu a
  have he : ∃ i, u i ≠ a := by
    by_contra! h
    exact (hu.ne (show (0 : Label) ≠ 1 by decide)) ((h 0).trans (h 1).symm)
  obtain ⟨j,hj⟩ := he
  let r := z j/(u j-a)
  have hr : r^2 = s := by
    unfold r
    rw [div_pow,hz,← pow_two,mul_div_cancel_right₀ _ (pow_ne_zero 2
      (sub_ne_zero.mpr hj))]
  have hn : r ≠ 0 := fun h => hs (by rw [← hr,h];simp)
  let A := univ.filter (fun i => u i ≠ a ∧ z i = r*(u i-a))
  have ha (i : Label) : i ∈ A ↔ u i ≠ a ∧ z i = r*(u i-a) := by simp [A]
  have hb (i : Label) (hi : i ∉ A) : z i = -(r*(u i-a)) := by
    have hh : z i ^ 2 = (r*(u i-a))^2 := by rw [hz,mul_pow,hr,pow_two (u i-a)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hh|hh
    · by_cases he : u i = a
      · simp [he,hh]
      exact (hi ((ha i).mpr ⟨he,hh⟩)).elim
    · exact hh
  by_cases hc : A.card ≤ 3
  · let d : SignProfile :=
      ⟨A,o,hc,fun i hi hi' => ((ha i).mp hi').1 ((ho i).mp hi)⟩
    refine ⟨r,d,hn,hr.symm,ho,fun i => ?_⟩
    change z i = r*signedValue A u a i
    by_cases hi : i ∈ A
    · simpa only [signedValue,if_pos hi] using ((ha i).mp hi).2
    · simpa only [signedValue,if_neg hi,mul_neg] using hb i hi
  · let B := Aᶜ.filter (fun i => u i ≠ a)
    have hB : B.card ≤ 3 := by
      have hh : B.card ≤ Aᶜ.card := card_filter_le _ _
      rw [card_compl,show Fintype.card Label = 7 by decide] at hh
      omega
    let d : SignProfile :=
      ⟨B,o,hB,fun i hi hi' => (mem_filter.mp hi').2 ((ho i).mp hi)⟩
    refine ⟨-r,d,neg_ne_zero.mpr hn,by rw [neg_sq,hr],ho,fun i => ?_⟩
    change z i = -r*signedValue B u a i
    by_cases hi : i ∈ A
    · simp [signedValue,B,hi,((ha i).mp hi).2]
      ring
    · by_cases he : u i = a <;> simp [signedValue,B,hi,hb i hi,he]

end Septic
