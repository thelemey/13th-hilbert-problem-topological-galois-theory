import Septic.TorusCyclicAxes
import Septic.TorusPrimeUpper

/-! Записка 57. §4. Значения для ориентированной общей септики при всех простых и делимость степени для произвольной последующей башни. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {x y : Label → Ω} {K E F : IntermediateField k Ω}
    {G : Type} [Group G] {π : G →* Equiv.Perm Label} {a : Label → Label}

open Descent

variable [CharZero k] [CharZero Ω] [IsAlgClosed k]
    (hi : AlgebraicIndependent k x) {p : ℕ} (hp : p.Prime)
include hi hp

theorem oriented_prime_cost (ho : Odd p) (he : (orientation 7).base k x ≤ E)
    {u : List ℕ} (hr : Route E F u) (hf : ∀ i, x i ∈ F) :
    p ^ (7/p - u.sum) ∣ extensionDegree ((orientation 7).base k x) E := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨χ⟩ := root_character k p
  exact (prime_oriented_axes χ ho).degree hi he hr hf

theorem alternating_odd (ho : Odd p) :
    IsLeast {d | PrimeDescent ((orientation 7).base k x) x p d} (7/p) := by
  refine ⟨prime_upper hi hp ho,?_⟩
  rintro d ⟨E,he,hn,hd⟩
  obtain ⟨F,hr,hf⟩ := hd.route
  have hh := oriented_prime_cost hi hp ho he hr hf
  rw [List.sum_singleton] at hh
  by_contra! h
  exact hn ((dvd_pow_self p (by omega : 7/p - d ≠ 0)).trans hh)

theorem alternating_table :
    IsLeast {d | PrimeDescent ((orientation 7).base k x) x p d}
      (if p = 2 ∨ p = 3 then 2 else if p = 5 ∨ p = 7 then 1 else 0) := by
  rcases hp.eq_two_or_odd with rfl|ho
  · simpa using alternating_two hi
  have h : (if p = 2 ∨ p = 3 then 2 else if p = 5 ∨ p = 7 then 1 else 0) = 7/p := by
    by_cases h : p ≤ 7
    · have h2 := hp.two_le
      rcases (show p = 3 ∨ p = 5 ∨ p = 7 by omega) with rfl|rfl|rfl <;> decide
    rw [Nat.div_eq_of_lt (by omega)]
    split_ifs <;> omega
  rw [h]
  exact alternating_odd hi hp (Nat.odd_iff.mpr ho)

end Septic.Torus
