import Septic.FourRepeated
import Septic.BalancedChart

/-! Записка 45, §§7–8. Исключение отмеченной точки с двумя
тройками знаков на основании леммы о подвижной точке. -/
namespace Septic
open Finset
variable {k M : Type} [Field k] [CharZero k] [Field M] [CharZero M]
    {t : Label → M} {i : Label} {A : Finset Label}

theorem four_obstruction [Algebra k M] (h : FreeCross k t)
    (ht : Function.Injective t) (ha : A.card = 3) (hi : i ∉ A) :
    ¬ Hamiltonian (repeated A t (t i)) := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp ha
  have hh := h.frame ht hab hac hbc
  obtain ⟨z,hz⟩ := three_anchor_values k ht hab hac hbc
  rw [← he] at hz
  have hn : Set.InjOn z ↑A := by
    intro m hm n hn' he'
    apply hh.injective ht
    rw [hz m hm,hz n hn',he']
  have hu : repeated A (fourFrame t a b c) (fourFrame t a b c i) =
      repeated A (algebraMap k M ∘ z) (fourFrame t a b c i) := by
    funext j
    by_cases hj : j ∈ A <;> simp [repeated,hj,hz]
  intro hx
  have hv := hx.pullback (hh.repeated_at A i).symm
  rw [hu] at hv
  have hd := moving_algebraic (by omega) (by omega) hn hv
  rw [he] at hi
  simp only [mem_insert,mem_singleton,not_or] at hi
  exact h.other hab hac hbc hi.1 hi.2.1 hi.2.2 hd

theorem no_balanced_limits [Algebra k M] (h : FreeCross k t) (ht : Function.Injective t)
    (ha : A.card = 3) (hi : i ∉ A) :
    ¬ (Hamiltonian (repeated A t (t i)) ∨ Hamiltonian (repeated Aᶜ t (t i))) := by
  have hh : (Aᶜ.erase i).card = 3 := by
    rw [card_erase_of_mem (mem_compl.mpr hi),card_compl,ha]
    decide
  have he : repeated Aᶜ t (t i) = repeated (Aᶜ.erase i) t (t i) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [repeated]
    · simp [repeated,hj]
  rw [he]
  exact not_or.mpr ⟨four_obstruction h ht ha hi,four_obstruction h ht hh (notMem_erase _ _)⟩

end Septic
