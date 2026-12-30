import Septic.NinetyHodgeGenerators
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin

/-! Записка 52. §4. Закон композиции на S₇ и два десятимерных представления A₇. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

def nextRoot (p : Perm Label) (s : k) : k := if sign p = 1 then s else -s

def Stable (k : Type) [Field k] (p : Perm Label) : Prop :=
  ∀ s : k, s^2 = -7 → Sends s p (nextRoot p s)

variable {p q : Perm Label}

theorem nextRoot_mul (p q : Perm Label) (s : k) : nextRoot (p*q) s = nextRoot q (nextRoot p s) := by
  rcases Int.units_eq_one_or (sign p) with hp|hp <;>
    rcases Int.units_eq_one_or (sign q) with hq|hq <;>
      simp [nextRoot,map_mul,hp,hq]

theorem Stable.mul (hp : Stable k p) (hq : Stable k q) : Stable k (p*q) := by
  intro s hs
  have he : (nextRoot p s)^2 = -7 := by unfold nextRoot; split <;> simp [hs]
  rw [nextRoot_mul]
  exact (hp s hs).mul (hq _ he)

variable [CharZero k]

theorem stable_all (p : Perm Label) : Stable k p := by
  let G : Subgroup (Perm Label) := {
    carrier := {g | Stable k g}
    one_mem' := fun s _ => by simpa [nextRoot] using sends_one s
    mul_mem' := fun h g => Stable.mul h g
    inv_mem' := by
      intro g h
      have hh (n : ℕ) : Stable k (g^n) := by
        induction n with
        | zero =>
          rw [pow_zero]
          exact fun s _ => by simpa [nextRoot] using sends_one s
        | succ n ih =>
          rw [pow_succ]
          exact ih.mul h
      have hg : g⁻¹ = g^(orderOf g - 1) := by
        suffices g⁻¹ * g = g^(orderOf g - 1) * g from mul_right_cancel this
        rw [inv_mul_cancel,← pow_succ,Nat.sub_add_cancel (orderOf_pos g),pow_orderOf_eq_one]
      rw [hg]
      exact hh _ }
  have hc : turn.IsCycle := isCycle_finRotate_of_le (by decide : 2 ≤ 7)
  have he : Subgroup.closure ({turn,flip} : Set (Perm Label)) = ⊤ :=
    closure_cycle_adjacent_swap hc (support_finRotate (n:=5)) 5
  have ht : turn ∈ G := by
    intro s hs
    have hu : sign turn = 1 := (sign_finRotate 6).trans (by decide)
    simpa [nextRoot,hu] using sends_turn hs
  have hf : flip ∈ G := by
    intro s _
    have hu : sign flip = -1 := sign_swap (by decide)
    simpa [nextRoot,hu] using sends_flip s
  have hl : Subgroup.closure ({turn,flip} : Set (Perm Label)) ≤ G := by
    rw [Subgroup.closure_le]
    exact Set.insert_subset ht (Set.singleton_subset_iff.mpr hf)
  rw [he] at hl
  exact hl (show p ∈ (⊤ : Subgroup (Perm Label)) from True.intro)

theorem sends_even (hs : s^2 = -7) (hp : sign p = 1) : Sends s p s := by
  simpa only [nextRoot,hp,if_true] using stable_all p s hs

def half (hs : s^2 = -7) : A7 →* Matrix Row Row k where
  toFun p := action s p.val
  map_one' := action_one s
  map_mul' p q := (sends_even hs (mem_alternatingGroup.mp p.property)).matrix q.val

end Hodge

end Septic.Ninety
