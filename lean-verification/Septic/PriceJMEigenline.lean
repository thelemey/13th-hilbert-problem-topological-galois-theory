import Septic.PriceJMSmall
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Записка 58. §8. Первые пять транспозиций имеют общий собственный вектор с одним знаком. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
    {s : ℕ → Module.End k V} {n i j : ℕ} {c : ℕ → k}
variable {z : ℕ → ℤ}
variable {p : List ℤ} {L : List (List ℤ)}

theorem initial_values (hp : initial p) :
    (∀ i < 6, atZ p i = (i:ℤ)) ∨ (∀ i < 6, atZ p i = -(i:ℤ)) := by
  have he (i : ℕ) (hi : i < 6) : atZ p i = atZ (p.take 6) i := by
    rw [atZ,atZ,List.getElem?_take_of_lt hi]
  rcases hp with hp|hp
  · left
    intro i hi
    rw [he i hi,hp]
    interval_cases i <;> decide
  right
  intro i hi
  rw [he i hi,hp]
  interval_cases i <;> decide

theorem Chain.eigenline [CharZero k] [FiniteDimensional k V] [IsAlgClosed k] [Nontrivial V]
    (h : Chain s 7) (hr : Realized s)
    (hd : finrank k V < 14 ∨ (finrank k V < 19 ∧ Reflects s 7)) :
    ∃ v, v ≠ 0 ∧ ((∀ i < 5, s i v = v) ∨ ∀ i < 5, s i v = -v) := by
  obtain ⟨p,hp,ha⟩ := h.small hr hd
  obtain ⟨v,hv,he⟩ := hp.2
  have hi := initial_values ha
  have hf (i : ℕ) (hit : i < 5) : s i v =
      ((atZ p (i+1) : k) - (atZ p i : k)) • v := by
    apply he.fixed h (by omega)
    intro ht
    obtain ⟨t,h₁,h₂,hu⟩ := ht.integral h hr (show i < 7 by omega)
    have hh : atZ p (i+1) = t := Int.cast_injective (α:=k) (by
      simpa only [exchange,↓reduceIte] using hu)
    rcases hi with hi|hi <;> rw [hi _ (by omega)] at hh <;> omega
  refine ⟨v,hv,?_⟩
  rcases hi with hi|hi
  · left
    intro i hit
    rw [hf i hit,hi _ (by omega),hi _ (by omega),
      show ((↑(i+1:ℕ) : ℤ) : k) - (↑i : ℤ) = 1 by push_cast;ring,one_smul]
  right
  intro i hit
  rw [hf i hit,hi _ (by omega),hi _ (by omega),
    Int.cast_neg,Int.cast_neg,show ((-(↑(i+1:ℕ) : ℤ)) : k) - (-(↑i : ℤ)) = -1 by push_cast;ring,neg_one_smul]

end JM

end Septic.Price
