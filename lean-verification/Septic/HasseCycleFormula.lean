import Septic.HasseCycleLabels
import Septic.HasseCycleDiagonal

/-! Записка 55. §5. Обе формулы следа с перестановками Фробениуса на всех семи метках, включая два подъёма на разветвлённых слоях. -/
namespace Septic.HasseWitt
open Polynomial Finset Equiv
open scoped Classical
variable {k : Type} [Field k] [CharP k 17]

namespace Cycles

def pairCharacter (σ : Perm Label) : ℤ :=
  ((countFixed σ 1 - 1)^2 - countFixed σ 2 + 1)/2

def exteriorValue (σ : Perm Label) (four : Bool) : ℤ :=
  if four then (Perm.sign σ).val * pairCharacter σ else pairCharacter σ

def fiberMean (σ : Bool → Perm Label) (four : Bool) : ℤ :=
  (exteriorValue (σ false) four + exteriorValue (σ true) four)/2

theorem fiber_character (k : Type) [Field k] [CharP k 17] [IsAlgClosed k]
    (t : Fin 18) (swapped : Bool) :
    ∃ (x : Label → k) (σ : Perm Label), FiberAction t x σ ∧
      (∀ m, countFixed σ m = fixed (liftLengths t.val swapped) m) ∧
      (Perm.sign σ).val = parity (liftLengths t.val swapped) ∧
      ∀ four, exteriorValue σ four = character four (liftLengths t.val swapped) := by
  obtain ⟨x,σ,hx,hf,hs⟩ := fiber_permutation k t swapped
  obtain ⟨_,h₂,h₄⟩ := characters t swapped
  have he : pairCharacter σ = character false (liftLengths t.val swapped) := by
    rw [pairCharacter,hf,hf,← numerator,← h₂]
    omega
  refine ⟨x,σ,hx,hf,hs,?_⟩
  intro four
  cases four <;> simp only [exteriorValue,Bool.false_eq_true,if_false,if_true,he,hs,h₄]

theorem frobenius_trace (k : Type) [Field k] [CharP k 17] [IsAlgClosed k] :
    ∃ (x : Fin 18 → Bool → Label → k) (σ : Fin 18 → Bool → Perm Label),
      (∀ t b, FiberAction t (x t b) (σ t b)) ∧
      (∀ t b m, countFixed (σ t b) m = fixed (liftLengths t.val b) m) ∧
      (∀ t, t.val = 11 ∨ t.val = 12 → Perm.sign (σ t false) ≠ Perm.sign (σ t true)) ∧
      (∀ t four, 2 * fiberMean (σ t) four =
        exteriorValue (σ t false) four + exteriorValue (σ t true) four) ∧
      ∀ four, (HW k four).trace = -∑ t, (fiberMean (σ t) four : k) := by
  choose x σ hx hf hs he using fiber_character k
  have hh (t) (four) : fiberMean (σ t) four = average four t.val := by
    rw [fiberMean,he,he,average,both]
  refine ⟨x,σ,hx,hf,?_,?_,?_⟩
  · intro t ht hn
    have hu := congrArg Units.val hn
    rw [hs,hs] at hu
    rcases ht with ht|ht <;> rw [ht] at hu <;> exact absurd hu (by decide)
  · intro t four
    rw [hh,averaging,he,he,both]
  intro four
  simp only [hh,trace_by_fibers k four]

end Cycles

end Septic.HasseWitt
