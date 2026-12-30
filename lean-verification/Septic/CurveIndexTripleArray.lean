import Septic.CurveIndexTailFixed

/-! Записка 04. §6. Кососимметричный массив по упорядоченным тройкам. -/
namespace Septic.CurveIndex
open Module Module.End Finset Equiv Price Price.JM
open scoped Classical
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {s : ℕ → Module.End k V} {n i j : ℕ}
    {p : List ℤ} {L : List (List ℤ)}
open Equiv.Perm
variable {ρ : Perm (Fin 7) →* Module.End k V} {v : V}
abbrev Pt := Fin 7
abbrev Array3 (V : Type) := Pt → Pt → Pt → V

def Apart (x y z : Pt) : Prop := x ≠ y ∧ x ≠ z ∧ y ≠ z

def putLast (x y z : Pt) : Perm Pt :=
  let a := swap 4 x
  let b := swap (a 5) y * a
  swap (b 6) z * b

theorem put_last (x y z : Pt) (h : Apart x y z) :
    putLast x y z 4 = x ∧ putLast x y z 5 = y ∧ putLast x y z 6 = z := by
  let a : Perm Pt := swap 4 x
  let b := swap (a 5) y * a
  have ha : a 4 = x := swap_apply_left _ _
  have hb : b 4 = x := by
    have hh : x ≠ a 5 := by rw [← ha];exact a.injective.ne (by decide)
    rw [show b = swap (a 5) y * a from rfl,Perm.mul_apply,ha,swap_apply_of_ne_of_ne hh h.1]
  have hc : b 5 = y := swap_apply_left _ _
  have hx : x ≠ b 6 := by rw [← hb];exact b.injective.ne (by decide)
  have hy : y ≠ b 6 := by rw [← hc];exact b.injective.ne (by decide)
  change swap (b 6) z (b 4) = x ∧ swap (b 6) z (b 5) = y ∧ swap (b 6) z (b 6) = z
  rw [hb,hc,swap_apply_of_ne_of_ne hx h.2.1,swap_apply_of_ne_of_ne hy h.2.2,swap_apply_left]
  exact ⟨rfl,rfl,rfl⟩

noncomputable def triple (ρ : Perm Pt →* Module.End k V) (v : V) : Array3 V :=
  fun i j l => if Apart i j l then ρ (putLast i j l) v else 0

theorem HookVector.tail (h : HookVector ρ v) (g : Perm Pt) :
    triple ρ v (g 4) (g 5) (g 6) = ρ g v := by
  have ha : Apart (g 4) (g 5) (g 6) :=
    ⟨g.injective.ne (by decide),g.injective.ne (by decide),g.injective.ne (by decide)⟩
  obtain ⟨h₄,h₅,h₆⟩ := put_last _ _ _ ha
  rw [triple,if_pos ha]
  exact h.same_tail h₄ h₅ h₆

theorem HookVector.move (h : HookVector ρ v) (g : Perm Pt) (i j l : Pt) :
    ρ g (triple ρ v i j l) = triple ρ v (g i) (g j) (g l) := by
  by_cases ha : Apart i j l
  · obtain ⟨h₄,h₅,h₆⟩ := put_last i j l ha
    rw [show triple ρ v i j l = ρ (putLast i j l) v from if_pos ha,← Module.End.mul_apply,← map_mul,← h.tail]
    simp only [Perm.mul_apply,h₄,h₅,h₆]
  have hb : ¬ Apart (g i) (g j) (g l) := by simpa [Apart] using ha
  simp only [triple,if_neg ha,if_neg hb,map_zero]

end Septic.CurveIndex
