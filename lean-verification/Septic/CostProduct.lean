import Septic.CostPrimeDivisor

/-! Записка 60. §§1,4. Произведение по всем простым и необходимые делители для септики. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {p d : ℕ}

def primes (n : ℕ) := (range (n+1)).filter Nat.Prime
def divisor (n d : ℕ) := ∏ p ∈ primes n, p ^ (n/p-d)

theorem mem_primes : p ∈ primes n ↔ p ≤ n ∧ p.Prime := by
  simp [primes,Nat.lt_succ_iff]

theorem outside (h : n < p) : p ^ (n/p-d) = 1 := by rw [Nat.div_eq_of_lt h];simp

theorem divisor_pos (n d : ℕ) : 0 < divisor n d :=
  prod_pos fun _ h => pow_pos (mem_primes.mp h).2.pos _

theorem combine {D : ℕ} (h : ∀ p : ℕ, p.Prime → p^(n/p-d) ∣ D) : divisor n d ∣ D := by
  suffices hh : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → (∏ p ∈ s, p^(n/p-d)) ∣ D from
    hh _ (fun _ hp => (mem_primes.mp hp).2)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    intro hs
    have hu := hs p (mem_insert_self _ _)
    have hv (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    rw [prod_insert hp]
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.prod_right fun q hq =>
      Nat.coprime_pow_primes _ _ hu (hv q hq) (fun h => hp (h.symm ▸ hq))) (h p hu) (ih hv)

theorem seven_one : divisor 7 1 = 12 := by decide
theorem seven_two : divisor 7 2 = 2 := by decide

variable [CharZero k] [CharZero Ω] [IsAlgClosed k]
    (hi : AlgebraicIndependent k x) (he : unorderedField k x ≤ E)
include hi he

theorem tower_divisor (hr : Route E F u) (hf : ∀ i, x i ∈ F) :
    divisor n u.sum ∣ extensionDegree (unorderedField k x) E :=
  combine fun _ hp => symmetric_cost hi hp he hr hf

theorem theorem_one_lower (hd : Descends E x d) :
    divisor n d ∣ extensionDegree (unorderedField k x) E :=
  combine fun _ hp => prime_direct hi hp he hd

omit hi he in
theorem one_seven {x : Label → Ω} (ha : AlgebraicIndependent k x) (hk : unorderedField k x ≤ E)
    (hd : Descends E x 1) : 12 ∣ extensionDegree (unorderedField k x) E := by
  rw [← seven_one];exact theorem_one_lower ha hk hd

omit hi he in
theorem two_seven {x : Label → Ω} (ha : AlgebraicIndependent k x) (hk : unorderedField k x ≤ E)
    (hd : Descends E x 2) : 2 ∣ extensionDegree (unorderedField k x) E := by
  rw [← seven_two];exact theorem_one_lower ha hk hd

end Septic.Cost
