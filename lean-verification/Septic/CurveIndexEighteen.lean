import Mathlib.Tactic.FinCases
import Septic.PriceJMAdjacent
import Mathlib.Data.Fin.VecNotation

/-! Записка 04. §6. Восемнадцать двойных транспозиций, по одной транспозиции в каждом блоке. -/
namespace Septic.CurveIndex
open Module Module.End Finset Equiv Price Price.JM
open scoped Classical
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {s : ℕ → Module.End k V} {n i j : ℕ}
    {p : List ℤ} {L : List (List ℤ)}
open Equiv.Perm
abbrev PairIndex := Fin 6 × Fin 3

def leftWord : Fin 6 → List ℕ :=
  ![[0],[1],[2],[0,1,0],[1,2,1],[0,1,2,1,0]]

def rightWord : Fin 3 → List ℕ := ![[4],[5],[4,5,4]]

def crossSwap (p : PairIndex) : Perm (Fin 7) :=
  ((leftWord p.1).map adj).prod * ((rightWord p.2).map adj).prod

theorem word_bounds :
    (∀ i, ∀ j ∈ leftWord i, j < 3) ∧
    (∀ i, (rightWord i).length % 2 = 1 ∧ ∀ j ∈ rightWord i, 4 ≤ j ∧ j < 6) := by
  decide +kernel

theorem word_even (p : PairIndex) : sign (crossSwap p) = 1 := by
  have ha (l : List ℕ) (hl : ∀ i ∈ l, i < 6) :
      sign (l.map adj).prod = (-1:ℤˣ)^l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.forall_mem_cons] at hl
      rw [List.map_cons,List.prod_cons,map_mul,sign_adj hl.1,ih hl.2,List.length_cons,pow_succ']
  rw [crossSwap,map_mul,ha _ (fun j hj => lt_trans (word_bounds.1 p.1 j hj) (by decide)),
    ha _ (fun j hj => ((word_bounds.2 p.2).2 j hj).2)]
  exact (by decide : ∀ p : PairIndex,
    (-1:ℤˣ)^(leftWord p.1).length * (-1:ℤˣ)^(rightWord p.2).length = 1) p

set_option maxHeartbeats 1300000 in
theorem cross_swap_distinct : Function.Injective crossSwap := by
  intro p q
  exact (by decide +kernel : ∀ p q, crossSwap p = crossSwap q → p = q) p q

theorem cross_swap_order (p : PairIndex) : orderOf (crossSwap p) = 2 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply orderOf_eq_prime
  · exact (by decide +kernel : ∀ p, crossSwap p ^ 2 = 1) p
  exact (by decide +kernel : ∀ p, crossSwap p ≠ 1) p

theorem cross_swap_action (ρ : Perm (Fin 7) →* Module.End k V) {v : V}
    (hl : ∀ i < 3, ρ (adj i) v = v) (hr : ∀ i, 4 ≤ i → i < 6 → ρ (adj i) v = -v)
    (p : PairIndex) : ρ (crossSwap p) v = -v := by
  have ha (l : List ℕ) (hh : ∀ j ∈ l, j < 3) : ρ (l.map adj).prod v = v := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.forall_mem_cons] at hh
      rw [List.map_cons,List.prod_cons,map_mul,Module.End.mul_apply,ih hh.2,hl _ hh.1]
  have hb (i : Fin 3) : ρ ((rightWord i).map adj).prod v = -v := by
    fin_cases i <;> simp [rightWord,map_mul,Module.End.mul_apply,
      hr 4 (by decide) (by decide),hr 5 (by decide) (by decide)]
  rw [crossSwap,map_mul,Module.End.mul_apply,hb,map_neg,ha _ (word_bounds.1 _)]

end Septic.CurveIndex
