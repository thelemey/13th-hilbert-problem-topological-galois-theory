import Septic.PriceJMOperators

/-! Записка 58. §8. Центральность сумм в начальных подгруппах. -/
namespace Septic.Price
open Finset
namespace JM
variable {R : Type} [Ring R] {s : ℕ → R} {n i j : ℕ}

def C (s : ℕ → R) (i : ℕ) := ∑ j ∈ range i, X s j

theorem C_succ (s : ℕ → R) (i : ℕ) : C s (i+1) = C s i + X s i := sum_range_succ _ _

theorem C_commutes {P : R} (h : ∀ j, j+1 < i → Commute P (s j)) : Commute P (C s i) := by
  show P * _ = _ * P
  rw [C,mul_sum,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  exact (X_commutes (i:=j) (fun l hl => h l (by omega))).eq

theorem Chain.front (h : Chain s n) (hi : i+1 < n) :
    Commute (s i) (C s i) := C_commutes fun j hj => (h.far j i hj hi).symm

theorem Chain.central (h : Chain s n) (hj : j ≤ n) (hi : i+1 < j) :
    Commute (s i) (C s j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [C_succ]
    by_cases he : j = i+1
    · subst j
      rw [C_succ,add_assoc]
      exact (h.front (by omega)).add_right (h.pair (by omega))
    exact (ih (by omega) (by omega)).add_right (h.after (by omega) (by omega))

end JM

end Septic.Price
