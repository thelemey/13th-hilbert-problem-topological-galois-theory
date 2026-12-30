import Septic.NinetyHodgeAlternating

/-! Записка 52. §4. Координатные матрицы действия на тройках и композиция при смене половины. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

def action (s : k) (p : Perm Label) : Matrix Row Row k :=
  of fun i j => read s (atAxis p i j) / 14

def Sends (s : k) (p : Perm Label) (u : k) : Prop :=
  ∀ i a b c, coeff s i (p a) (p b) (p c) =
    ∑ j, action s p i j * coeff u j a b c

variable [CharZero k] {p q : Perm Label} {u v : k}

omit [CharZero k] in
theorem action_at (s : k) (p : Perm Label) (i j : Row) :
    action s p i j = coeff s i (p (axes j).1) (p (axes j).2.1) (p (axes j).2.2) := rfl

theorem action_one (s : k) : action s 1 = 1 := by
  ext i j
  simp only [action,of_apply,axes_table,Matrix.one_apply]
  split <;> norm_num [read]

theorem sends_one (s : k) : Sends s 1 s := by
  intro i a b c
  simp [action_one,Matrix.one_apply]

omit [CharZero k] in
theorem Sends.matrix (h : Sends s p u) (q : Perm Label) :
    action s (p*q) = action s p * action u q := by
  ext i j
  rw [action_at,Matrix.mul_apply]
  simp only [Perm.mul_apply,action_at u q]
  exact h i _ _ _

omit [CharZero k] in
theorem Sends.mul (h : Sends s p u) (h' : Sends u q v) : Sends s (p*q) v := by
  intro i a b c
  simp only [Perm.mul_apply,h i (q a) (q b) (q c),fun j => h' j a b c,h.matrix,Matrix.mul_apply,mul_sum,
    sum_mul,mul_assoc]
  exact sum_comm

theorem sends_of_sorted (s u : k) (p : Perm Label)
    (h : ∀ i a b c, a < b → b < c → coeff s i (p a) (p b) (p c) =
      ∑ j, action s p i j * coeff u j a b c) :
    Sends s p u := fun i =>
  ((coeff_alt s i).permute p).compare (alt_sum (action s p i) u) (h i)

end Hodge

end Septic.Ninety
