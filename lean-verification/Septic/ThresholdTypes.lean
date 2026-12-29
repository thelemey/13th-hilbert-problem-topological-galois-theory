import Septic.ThresholdMarks

/-! Записка 53. Длины циклов чётной перестановки на семи буквах. Их НОК и число неподвижных букв. -/
namespace Septic.Threshold
open Finset MulAction Equiv Equiv.Perm
open scoped Classical

def Shape (e m : ℕ) : Prop :=
  e = 1 ∨ (e = 2 ∧ m = 4) ∨ (e = 3 ∧ (m = 3 ∨ m = 6)) ∨
    (e = 4 ∧ m = 6) ∨ (e = 5 ∧ m = 5) ∨ e = 6 ∨ e = 7

theorem split_part (s : Multiset ℕ) (h : ∀ a ∈ s, 2 ≤ a) :
    s = 0 ∨ ∃ a t, s = a ::ₘ t ∧ 2 ≤ a ∧ ∀ b ∈ t, 2 ≤ b := by
  induction s using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons a t _ =>
    exact Or.inr ⟨a,t,rfl,h a (Multiset.mem_cons_self _ _),
      fun b hb => h b (Multiset.mem_cons_of_mem hb)⟩

theorem shape_parts (s : Multiset ℕ) (h : ∀ a ∈ s, 2 ≤ a) (hm : s.sum ≤ 7)
    (hs : (-1 : ℤˣ) ^ (s.sum+s.card) = 1) : Shape s.lcm s.sum := by
  rcases split_part s h with rfl | ⟨a,t,rfl,ha,ht⟩
  · exact Or.inl Multiset.lcm_zero
  rcases split_part t ht with rfl | ⟨b,u,rfl,hb,hu⟩
  · simp only [Multiset.sum_cons,Multiset.sum_zero,add_zero] at hm
    interval_cases a <;> first | contradiction | unfold Shape; decide
  rcases split_part u hu with rfl | ⟨c,r,rfl,hc,hr⟩
  · simp only [Multiset.sum_cons,Multiset.sum_zero,add_zero] at hm
    have hu : a ≤ 5 := by omega
    have hv : b ≤ 5 := by omega
    interval_cases a <;> interval_cases b <;> first | contradiction | unfold Shape; decide
  rcases split_part r hr with rfl | ⟨d,q,rfl,hd,_⟩
  · simp only [Multiset.sum_cons,Multiset.sum_zero,add_zero] at hm
    have ha' : a ≤ 3 := by omega
    have hb' : b ≤ 3 := by omega
    have hc' : c ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first | contradiction | unfold Shape; decide
  · simp only [Multiset.sum_cons] at hm
    omega

theorem shape (g : A7) : Shape (orderOf g) g.val.support.card := by
  have hs := mem_alternatingGroup.mp g.property
  rw [sign_of_cycleType] at hs
  rw [← Subgroup.orderOf_coe,← lcm_cycleType,← sum_cycleType]
  refine shape_parts _ (fun _ hn => two_le_of_mem_cycleType hn) ?_ hs
  rw [sum_cycleType]
  exact g.val.support.card_le_univ

theorem mark_label (g : A7) : mark Label g = 7 - (g.val.support.card : ℤ) := by
  have hl : g.val.support.card ≤ 7 := g.val.support.card_le_univ
  unfold mark
  trans (((g.val.supportᶜ).card:ℕ) : ℤ)
  · apply congrArg Nat.cast
    apply congrArg Finset.card
    ext i
    simp [Subgroup.smul_def]
  · rw [card_compl,Fintype.card_fin,Nat.cast_sub hl]
    rfl

end Septic.Threshold
