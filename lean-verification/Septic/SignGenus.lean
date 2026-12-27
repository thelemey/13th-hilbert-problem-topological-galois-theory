import Septic.OrbitCosts

/-! Записка 45, §6. Численные границы рода при балансе (2)–(5)
и переносе разбиений всеми чётными перестановками. -/
namespace Septic.SignBalance
open Finset SignProfile
variable {ι : Type} {Z : Finset ι} {d : ι → SignProfile} {m ε W : ι → ℤ}
    {h : ℤ} {g : ℕ} {P : ι}

theorem ordinary_genus (b : SignBalance Z d m ε W h g) (ho : SignOrbits Z d)
    (hp : P ∈ Z) (hl : (d P).ordinaryLow) : 15 ≤ g := by
  have he := total_tag_cost (b := 1) (a := 120) (by decide)
    (ho.ordinary hp hl) (c := fun i => cost (m i) (ε i) (W i))
    (fun i hi => by rw [one_mul]; exact (b.weights i hi).ordinary_cost)
  dsimp only at he
  have hu := b.upper
  omega

theorem marked_two_genus (b : SignBalance Z d m ε W h g) (ho : SignOrbits Z d)
    (hp : P ∈ Z) (hl : (d P).markedLow 2) : 15 ≤ g := by
  have hn := ho.marked hp hl
  rw [show 7*Nat.choose 6 2 = 105 by decide] at hn
  have he := total_tag_cost (b := 1) (a := 40) (by decide) hn
    (c := fun i => cost (m i) (ε i) (W i))
    (fun i hi => by rw [one_mul]; exact (b.weights i hi).two_cost)
  dsimp only at he
  have hu := b.upper
  omega

theorem marked_three_genus (b : SignBalance Z d m ε W h g) (ho : SignOrbits Z d)
    (hp : P ∈ Z) (hl : (d P).markedLow 3) : 12 ≤ g := by
  have hn := ho.marked hp hl
  rw [show 7*Nat.choose 6 3 = 140 by decide] at hn
  have he := total_tag_cost (b := 2) (a := 45) (by decide) hn
    (c := fun i => cost (m i) (ε i) (W i))
    (fun i hi => (b.weights i hi).three_cost)
  dsimp only at he
  have hu := b.upper
  omega

theorem genus_bounds (b : SignBalance Z d m ε W h g) (ho : SignOrbits Z d) :
    12 ≤ g ∧ ((∀ P ∈ Z, ¬ (d P).markedLow 3) → 15 ≤ g) := by
  obtain ⟨P,hp,hl⟩ := b.low
  rcases hl with h₁|h₂|h₃
  · have hh := b.ordinary_genus ho hp h₁
    exact ⟨le_trans (by decide) hh,fun _ => hh⟩
  · have hh := b.marked_two_genus ho hp h₂
    exact ⟨le_trans (by decide) hh,fun _ => hh⟩
  · exact ⟨b.marked_three_genus ho hp h₃,fun he => False.elim (he P hp h₃)⟩

end Septic.SignBalance
