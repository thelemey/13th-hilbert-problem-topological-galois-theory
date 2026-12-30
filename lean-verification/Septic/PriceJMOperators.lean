import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.BigOperators.Ring.Finset
import Septic.PriceJointIndependent
import Mathlib.Tactic.Abel

/-! Записка 58. §8. Рекурсия Юциса и Мёрфи и соотношения с соседними транспозициями. -/
namespace Septic.Price
open Finset
namespace JM
variable {R : Type} [Ring R] {s : ℕ → R} {n i j : ℕ}

structure Chain (s : ℕ → R) (n : ℕ) : Prop where
  sq : ∀ i, i+1 < n → s i * s i = 1
  far : ∀ i j, i+1 < j → j+1 < n → Commute (s i) (s j)
  braid : ∀ i, i+2 < n → s i * s (i+1) * s i = s (i+1) * s i * s (i+1)

def X (s : ℕ → R) : ℕ → R
  | 0 => 0
  | i+1 => s i * X s i * s i + s i

theorem X_commutes {P : R} (h : ∀ j < i, Commute P (s j)) : Commute P (X s i) := by
  induction i with
  | zero => exact Commute.zero_right _
  | succ i ih =>
    have hi := h i (by omega)
    rw [X]
    exact ((hi.mul_right (ih (fun j hj => h j (by omega)))).mul_right hi).add_right hi

private theorem next_two {a b z : R} (ha : a*a = 1) (hb : b*b = 1)
    (he : a*b*a = b*a*b) (hz : Commute z b) :
    Commute a (b * (a*z*a + a) * b + b) := by
  have he' (x : R) : a*(b*(a*x)) = b*(a*(b*x)) := by
    simpa only [mul_assoc] using congrArg (· * x) he
  have hz' (x : R) : b*(z*x) = z*(b*x) := by rw [← mul_assoc,← hz.eq,mul_assoc]
  have he'' : b*(a*b) = a*(b*a) := by simpa only [mul_assoc] using he.symm
  have hl : a*(b*(a*b)) = b*a := by rw [he',hb,mul_one]
  have hr : b*(a*(b*a)) = a*b := by rw [← he',ha,mul_one]
  show a * _ = _ * a
  simp only [mul_add,add_mul,mul_assoc]
  rw [hl,hr,he',hz',he'',add_assoc,
    add_comm (b*a) (a*b),← add_assoc]

namespace Chain
variable (h : Chain s n)
include h

theorem before (hi : i+1 < n) (hj : j < i) : Commute (s i) (X s j) :=
  X_commutes fun l hl => (h.far l i (by omega) hi).symm

theorem after (hj : j < n) (hi : i+1 < j) : Commute (s i) (X s j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : j = i+1
    · subst j
      rw [X,X s (i+1)]
      exact next_two (h.sq i (by omega)) (h.sq (i+1) hj) (h.braid i hj)
        (h.before hj (by omega)).symm
    have hc := h.far i j (by omega) hj
    rw [X]
    exact ((hc.mul_right (ih (by omega) (by omega))).mul_right hc).add_right hc

theorem left (hi : i+1 < n) : X s i * s i = s i * X s (i+1) - 1 := by
  rw [X,mul_add,← mul_assoc,← mul_assoc,h.sq i hi,one_mul,add_sub_cancel_right]

theorem right (hi : i+1 < n) : X s (i+1) * s i = s i * X s i + 1 := by
  rw [X,add_mul,mul_assoc,h.sq i hi,mul_one]

theorem pair (hi : i+1 < n) : Commute (s i) (X s i + X s (i+1)) := by
  show s i * _ = _ * s i
  rw [mul_add,add_mul,h.left hi,h.right hi]
  abel

theorem mutually (hi : i < j) (hj : j < n) : Commute (X s i) (X s j) :=
  (X_commutes (fun l hl => (h.after hj (show l+1 < j by omega)).symm)).symm

end Chain

end JM

end Septic.Price
