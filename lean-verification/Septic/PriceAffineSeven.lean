import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.Defs

/-! Записка 58. §6. Восстановление семёрки по действию умножения на три. -/
namespace Septic.Price
open Equiv
variable {q p : Perm (Fin 7)} {l : ℕ}

def ConjugateSeven (q : Perm (Fin 7)) (l : ℕ) :=
  ∀ i : Fin 7, 3 * q i = (q^l) (3*i)

theorem power_image (hc : ConjugateSeven q l) (n : ℕ) (i : Fin 7) :
    3 * (q^n) i = (q^(l*n)) (3*i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,hc _,ih,Nat.mul_succ,add_comm,pow_add,Perm.mul_apply]

theorem powers_zero (hc : ConjugateSeven q l) (h1 : q 0 = 1) (j : ℕ) :
    (q^(l^j)) 0 = (3:Fin 7)^j := by
  induction j with
  | zero => simp [h1]
  | succ j ih =>
    rw [pow_succ' l,← mul_zero (3:Fin 7),← power_image hc,mul_zero,ih,pow_succ']

theorem mod_seven (hq : q^7 = 1) (n : ℕ) : q^n = q^(n%7) := by
  calc
    _ = q ^ (7 * (n/7) + n%7) := congrArg (q ^ ·) (Nat.div_add_mod n 7).symm
    _ = _ := by rw [pow_add,pow_mul,hq,one_pow,one_mul]

def orderedSeven (l : ℕ) (i : Fin 7) : Fin 7 :=
  if l = 3 then i else [0,1,4,5,2,3,6][i.val]?.getD 0

def secondSeven (l : ℕ) (i : Fin 7) : Fin 7 :=
  if l = 3 then i+1 else [1,4,3,6,5,2,0][i.val]?.getD 0

theorem addresses (hl : l = 3 ∨ l = 5) (i : Fin 7) :
    i.val = 0 ∧ orderedSeven l i = 0 ∨
    ∃ j : Fin 6, l^j.val % 7 = i.val ∧ (3:Fin 7)^j.val = orderedSeven l i := by
  revert i
  rcases hl with rfl|rfl <;> decide +kernel

theorem successors (hl : l = 3 ∨ l = 5) (x : Fin 7) :
    ∃ i : Fin 7, orderedSeven l i = x ∧ orderedSeven l (i+1) = secondSeven l x := by
  revert x
  rcases hl with rfl|rfl <;> decide +kernel

theorem rebuild (hc : ConjugateSeven q l) (h1 : q 0 = 1) (hq : q^7 = 1)
    (hl : l = 3 ∨ l = 5) (x : Fin 7) : q x = secondSeven l x := by
  have he (i : Fin 7) : (q^i.val) 0 = orderedSeven l i := by
    rcases addresses hl i with ⟨hi,hy⟩|⟨j,hj,hy⟩
    · rw [hi,pow_zero,Perm.one_apply,hy]
    rw [← hj,← mod_seven hq, powers_zero hc h1,hy]
  obtain ⟨i,hi,hy⟩ := successors hl x
  calc
    _ = q ((q^i.val) 0) := by rw [he,hi]
    _ = (q^(i.val+1)) 0 := by rw [pow_succ',Perm.mul_apply]
    _ = (q^(i+1).val) 0 := by rw [mod_seven hq (i.val+1)];rfl
    _ = _ := (he _).trans hy

end Septic.Price
