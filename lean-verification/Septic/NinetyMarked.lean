import Septic.NinetyColors

/-! Записка 52. Орбита тройки с одной отмеченной вершиной. -/
namespace Septic.Ninety
open Finset Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)} {d a b i j r : Label}

def Matches (a b j r : Label) : Prop := (a = j ∧ b = r) ∨ (a = r ∧ b = j)

noncomputable def marked (H : Subgroup (Perm Label)) (d a b i : Label) :
    Finset (Label × Label) := univ.filter fun p =>
  ∃ g ∈ H, g d = i ∧ Matches (g a) (g b) p.1 p.2

theorem marked_iff : (j,r) ∈ marked H d a b i ↔
    ∃ g ∈ H, g d = i ∧ Matches (g a) (g b) j r := by simp [marked]

theorem transform (g : Perm Label) (hh : Matches a b j r) : Matches (g a) (g b) (g j) (g r) := by
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Matches]

theorem move_mark {g : Perm Label} (hg : g ∈ H) (h : (j,r) ∈ marked H d a b i) :
    (g j,g r) ∈ marked H d a b (g i) := by
  obtain ⟨p,hp,rfl,hu⟩ := marked_iff.mp h
  exact marked_iff.mpr ⟨g*p,H.mul_mem hg hp,rfl,transform g hu⟩

theorem marked_stable : Stable H (marked H d a b) := by
  intro g hg i j r
  exact ⟨move_mark hg,fun hh => by simpa using move_mark (H.inv_mem hg) hh⟩

theorem marked_distinct (hab : a ≠ b) (ha : d ≠ a) (hb : d ≠ b)
    (h : (j,r) ∈ marked H d a b i) : i ≠ j ∧ i ≠ r ∧ j ≠ r := by
  obtain ⟨g,_,rfl,hg⟩ := marked_iff.mp h
  rcases hg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨g.injective.ne ha,g.injective.ne hb,g.injective.ne hab⟩
  exact ⟨g.injective.ne hb,g.injective.ne ha,g.injective.ne hab.symm⟩

end Septic.Ninety
