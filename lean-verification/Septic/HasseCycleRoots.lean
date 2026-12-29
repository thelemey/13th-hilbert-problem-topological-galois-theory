import Septic.HasseCycleFibers
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Perm.Fin

/-! Записка 55. §5. Из сертификата точного периода получается полный список различных корней множителя. -/
namespace Septic.HasseWitt
open Polynomial Finset Equiv
open scoped Classical
variable {k : Type} [Field k] [CharP k 17]

namespace Cycles

omit [CharP k 17] in
theorem ev_monic (p : Coeffs) :
    (ev (X:k[X]) (p ++ [1])).Monic ∧ (ev (X:k[X]) (p ++ [1])).natDegree = p.length := by
  induction p with
  | nil => simp [ev_one]
  | cons a p ih =>
    let q := ev (X:k[X]) (p ++ [1])
    have hm : q.Monic := ih.1
    have hd : (X*q).natDegree = p.length+1 := by
      rw [natDegree_mul X_ne_zero hm.ne_zero,natDegree_X,show q.natDegree = _ from ih.2,add_comm]
    rw [List.cons_append,ev,← map_natCast (C : k →+* k[X]) a]
    exact ⟨(monic_X.mul hm).add_of_right (degree_lt_degree (by rw [natDegree_C,hd];omega)),
      (natDegree_C_add).trans hd⟩

omit [CharP k 17] in
theorem ev_eval (p : Coeffs) (x : k) : (ev (X:k[X]) p).eval x = ev x p := by
  simpa only [coe_evalRingHom,eval_X] using ev_map (X:k[X]) (evalRingHom x) p

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

def sequence (x : k) (n : ℕ) := x ^ (17^n)

omit [CharP k 17] in
theorem sequence_add (x : k) (n m : ℕ) : sequence x (n+m) = sequence (sequence x n) m := by
  rw [sequence,sequence,sequence,pow_add,pow_mul]

theorem sequence_inj (n : ℕ) : Function.Injective (fun x : k => sequence x n) := by
  induction n with
  | zero => simp [sequence,Function.Injective]
  | succ n ih =>
    intro x y he
    change sequence x (n+1) = sequence y (n+1) at he
    rw [sequence_add,sequence_add] at he
    exact ih ((frobenius k 17).injective (by simpa [sequence,frobenius_def] using he))

theorem ExactPeriod.distinct {x : k} {n : ℕ} (h : ExactPeriod x n) :
    Function.Injective (fun i : Fin n => sequence x i.val) := by
  have hn (i j : Fin n) (hij : i.val < j.val) (he : sequence x i.val = sequence x j.val) :
      False := by
    have hs : sequence (sequence x (j.val-i.val)) i.val = sequence x i.val := by
      rw [← sequence_add,Nat.sub_add_cancel hij.le,he]
    exact h.2 (j.val-i.val) (by omega) (by omega) (sequence_inj i.val hs)
  intro i j he
  rcases lt_trichotomy i.val j.val with h'|h'|h'
  · exact (hn i j h' he).elim
  · exact Fin.ext h'
  exact (hn j i h' he.symm).elim

theorem ev_sequence {x : k} {p : Coeffs} (hx : ev x p = 0) (n : ℕ) :
    ev (sequence x n) p = 0 := by
  induction n with
  | zero => simpa [sequence] using hx
  | succ n ih =>
    rw [sequence_add,show sequence (sequence x n) 1 = (sequence x n)^17 by simp [sequence],
      ← power_ev,ih,zero_pow (by decide : 17 ≠ 0)]

end Cycles

end Septic.HasseWitt
