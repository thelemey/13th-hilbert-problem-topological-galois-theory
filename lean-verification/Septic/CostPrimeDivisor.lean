import Septic.TorusCyclicAxes
import Septic.TorusDirectCost

/-! Записка 60. §§1,4. Делимость по каждому простому, в том числе для последующей башни произвольной длины. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {p d : ℕ}

theorem decomposition (n p : ℕ) [NeZero p] : Nonempty (Fin n ≃ Tracks p (n/p) (n%p)) :=
  ⟨Fintype.equivOfCardEq (by
    simp only [Tracks,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,ZMod.card]
    rw [Nat.mul_comm,Nat.div_add_mod])⟩

theorem symmetric_axes (n : ℕ) [NeZero p] (χ : RootCharacter k p) :
    PrimeAxes χ (trivialWeight n) (n/p) := by
  obtain ⟨e⟩ := decomposition n p
  apply spectrum_axes e χ
  intros
  rfl

theorem alternating_axes (n : ℕ) [NeZero p] (χ : RootCharacter k p) (ho : Odd p) :
    PrimeAxes χ (orientation n) (n/p) := by
  obtain ⟨e⟩ := decomposition n p
  apply spectrum_axes e χ
  intro M _ _ z b
  apply orientation_even
  exact roll_even e ho b

variable [CharZero k] [CharZero Ω] [IsAlgClosed k]
    (hi : AlgebraicIndependent k x) (hp : p.Prime)
include hi hp

theorem symmetric_cost (he : unorderedField k x ≤ E)
    (hr : Route E F u) (hf : ∀ i, x i ∈ F) :
    p ^ (n/p-u.sum) ∣ extensionDegree (unorderedField k x) E := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨χ⟩ := root_character k p
  rw [← trivial_base] at he ⊢
  exact (symmetric_axes n χ).degree hi he hr hf

theorem alternating_cost (ho : Odd p) (he : (orientation n).base k x ≤ E)
    (hr : Route E F u) (hf : ∀ i, x i ∈ F) :
    p ^ (n/p-u.sum) ∣ extensionDegree ((orientation n).base k x) E := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨χ⟩ := root_character k p
  exact (alternating_axes n χ ho).degree hi he hr hf

theorem prime_direct (he : unorderedField k x ≤ E) (hd : Descends E x d) :
    p ^ (n/p-d) ∣ extensionDegree (unorderedField k x) E := by
  obtain ⟨F,hr,hf⟩ := hd.route
  simpa only [List.sum_singleton] using symmetric_cost hi hp he hr hf

end Septic.Cost
