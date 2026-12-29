import Septic.HasseCycleTrace
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Ring.Fin

/-! Записка 55. §5. Числа неподвижных точек всех степеней перестановки и знак при добавлении одного цикла. -/
namespace Septic.HasseWitt
open Finset Equiv
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

namespace Cycles
open scoped Fin.NatCast

def countFixed (σ : Perm α) (m : ℕ) : ℤ :=
  ∑ i, if (σ ^ m) i = i then 1 else 0

theorem rotate_pow (n m : ℕ) (i : Fin (n+1)) :
    (finRotate (n+1) ^ m) i = i + (m : Fin (n+1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',Perm.mul_apply,ih,finRotate_succ_apply,Nat.cast_succ,add_assoc]

theorem rotate_fixed (n m : ℕ) :
    countFixed (finRotate (n+1)) m = if n+1 ∣ m then ↑(n+1 : ℕ) else 0 := by
  have he (i : Fin (n+1)) : (finRotate (n+1)^m) i = i ↔ n+1 ∣ m := by
    rw [rotate_pow,add_eq_left,Fin.natCast_eq_zero]
  by_cases h : n+1 ∣ m <;> simp [countFixed,he,h]

theorem fixed_cons (n m : ℕ) (p : List ℕ) :
    fixed ((n+1)::p) m = countFixed (finRotate (n+1)) m + fixed p m := by
  by_cases h : n+1 ∣ m <;> simp [fixed,rotate_fixed,h]

theorem parity_cons (n : ℕ) (p : List ℕ) (hp : p.length ≤ p.sum) :
    parity ((n+1)::p) = (Perm.sign (finRotate (n+1))).val * parity p := by
  rw [parity,parity,List.sum_cons,List.length_cons,sign_finRotate,Units.val_pow_eq_pow_val,Units.val_neg,
    Units.val_one,← pow_add,show n + 1 + p.sum - (p.length+1) = n + (p.sum-p.length) by omega]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem sum_pow (σ : Perm α) (τ : Perm β) (m : ℕ) :
    (Equiv.sumCongr σ τ : Perm (α ⊕ β))^m = Equiv.sumCongr (σ^m) (τ^m) := by
  induction m with
  | zero =>
    apply Equiv.ext
    rintro (a|b) <;> simp
  | succ m ih =>
    rw [pow_succ,ih,pow_succ,pow_succ]
    apply Equiv.ext
    rintro (a|b) <;> simp

theorem count_sum (σ : Perm α) (τ : Perm β) (m : ℕ) :
    countFixed (Equiv.sumCongr σ τ) m = countFixed σ m + countFixed τ m := by
  unfold countFixed
  rw [sum_pow,Fintype.sum_sum_type]
  simp

end Cycles

end Septic.HasseWitt
