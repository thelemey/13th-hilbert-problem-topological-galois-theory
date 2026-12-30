import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Data.Fin.VecNotation

/-! Записка 62. §9. Антидиагональ тройного индекса как произведение трёх обычных антидиагоналей. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
abbrev TriIndex := Fin 3 →₀ ℕ

noncomputable def triIndex (a b c : ℕ) : TriIndex :=
  Finsupp.equivFunOnFinite.symm ![a,b,c]

theorem triIndex_apply (a b c : ℕ) (i : Fin 3) : triIndex a b c i = ![a,b,c] i := by
  simp [triIndex]

theorem triIndex_self (d : TriIndex) : triIndex (d 0) (d 1) (d 2) = d := by
  ext i
  rw [triIndex_apply]
  fin_cases i <;> rfl

theorem three_diagonals {A : Type} [AddCommMonoid A] (d : TriIndex)
    (F : TriIndex × TriIndex → A) :
    ∑ p ∈ antidiagonal d, F p =
      ∑ a ∈ antidiagonal (d 0), ∑ b ∈ antidiagonal (d 1), ∑ c ∈ antidiagonal (d 2),
        F (triIndex a.1 b.1 c.1,triIndex a.2 b.2 c.2) := by
  simp only [← sum_product']
  let pack := fun p : TriIndex × TriIndex =>
    ((p.1 0,p.2 0),(p.1 1,p.2 1),(p.1 2,p.2 2))
  let unpack := fun q : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) =>
    (triIndex q.1.1 q.2.1.1 q.2.2.1,triIndex q.1.2 q.2.1.2 q.2.2.2)
  apply sum_nbij' pack unpack
  · intro p hp
    have e := mem_antidiagonal.mp hp
    simp only [mem_product,pack,mem_antidiagonal,← e,Finsupp.add_apply,and_self]
  · rintro ⟨a,b,c⟩ h
    simp only [mem_product,mem_antidiagonal] at h
    rw [mem_antidiagonal]
    ext i
    simp only [unpack,Finsupp.add_apply,triIndex_apply]
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro p _
    simp [pack,unpack,triIndex_self]
  · rintro ⟨a,b,c⟩ _
    simp [pack,unpack,triIndex_apply]
  · intro p _
    simp [pack,triIndex_self]

end Septic.QuarticMotion
