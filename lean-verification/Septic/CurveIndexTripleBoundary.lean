import Septic.CurveIndexTripleSigns

/-! Записка 04. §6. Сумма по первому индексу равна нулю для каждой пары оставшихся индексов. -/
namespace Septic.CurveIndex
open Module Module.End Finset Equiv Price Price.JM
open scoped Classical
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {s : ℕ → Module.End k V} {n i j : ℕ}
    {p : List ℤ} {L : List (List ℤ)}
open Equiv.Perm
variable {ρ : Perm (Fin 7) →* Module.End k V} {v : V}

theorem sum_seven (a : Pt → V) :
    ∑ i, a i = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 := by
  simp only [Pt,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

theorem HookVector.basic_sum (h : HookVector ρ v) :
    ∑ i, triple ρ v i 5 6 = 0 := by
  have ha (i : Pt) (hi : i.val < 4) :
      triple ρ v i 5 6 = ρ (swap i 4) v := by
    have hh := h.tail (swap i 4)
    rwa [swap_apply_right,swap_apply_of_ne_of_ne (show (5:Pt) ≠ i from (by decide : ∀ i : Fin 7, i.val < 4 → 5 ≠ i) i hi) (by decide),
      swap_apply_of_ne_of_ne (show (6:Pt) ≠ i from (by decide : ∀ i : Fin 7, i.val < 4 → 6 ≠ i) i hi) (by decide)] at hh
  have hb : triple ρ v 4 5 6 = v := (h.tail 1).trans (by rw [map_one,Module.End.one_apply])
  rw [sum_seven,ha 0 (by decide),ha 1 (by decide),ha 2 (by decide),ha 3 (by decide),
    h.boundary,hb,h.signs.repeats 5 5 6 (by simp [Apart]),
    h.signs.repeats 6 5 6 (by simp [Apart]),neg_add_cancel,add_zero,add_zero]

theorem HookVector.zero_sum (h : HookVector ρ v) (j l : Pt) :
    ∑ i, triple ρ v i j l = 0 := by
  by_cases he : j = l
  · subst l
    exact sum_eq_zero fun i _ => h.signs.repeats i j j (by simp [Apart])
  have ht : ∃ i : Pt, Apart i j l := by
    by_cases h₀ : (0:Pt) ≠ j ∧ (0:Pt) ≠ l
    · exact ⟨0,h₀.1,h₀.2,he⟩
    by_cases h₁ : (1:Pt) ≠ j ∧ (1:Pt) ≠ l
    · exact ⟨1,h₁.1,h₁.2,he⟩
    have hh := (by decide : ∀ x y : Fin 7, ¬ (0 ≠ x ∧ 0 ≠ y) → ¬ (1 ≠ x ∧ 1 ≠ y) →
      2 ≠ x ∧ 2 ≠ y) j l h₀ h₁
    exact ⟨2,hh.1,hh.2,he⟩
  obtain ⟨i,hi⟩ := ht
  let g := putLast i j l
  obtain ⟨_,hj,hl⟩ := put_last i j l hi
  have hh := congrArg (ρ g) h.basic_sum
  rw [map_sum,map_zero] at hh
  rw [← Equiv.sum_comp g (fun x => triple ρ v x j l)]
  simpa only [h.move,g,hj,hl] using hh

end Septic.CurveIndex
