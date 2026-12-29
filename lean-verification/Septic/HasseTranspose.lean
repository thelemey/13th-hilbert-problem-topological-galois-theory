import Septic.HasseModes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Support

/-! Записка 55. §5. Двойственная формула для коэффициентов дифференциалов, записанных как P(t) dt/t. -/
namespace Septic.HasseWitt
open Finset Polynomial
variable {four : Bool} {k : Type} [Field k]

theorem supported_expansion (p : k[X]) (s : Finset ℕ) (h : p.support ⊆ s) :
    p = ∑ n ∈ s, C (p.coeff n) * X^n := by
  refine p.as_sum_support_C_mul_X_pow.trans (sum_subset h ?_)
  intro n _ hn
  rw [notMem_support_iff.mp hn,map_zero,zero_mul]

theorem supported_coeff (p q : k[X]) (s : Finset ℕ) (h : p.support ⊆ s) (a : ℕ) :
    (p*q).coeff a = ∑ n : ↥s, p.coeff n.val *
      (if n.val ≤ a then q.coeff (a-n.val) else 0) := by
  refine Eq.trans ?_ (sum_finset_coe (fun n => p.coeff n * (if n ≤ a then q.coeff (a-n) else 0)) s).symm
  conv_lhs => rw [supported_expansion p s h,sum_mul,finset_sum_coeff]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,mul_comm (X^i),coeff_C_mul,coeff_mul_X_pow']

def modesOf (P : Parts four → k[X]) (i : Mode four) := (P i.1).coeff i.2.val

noncomputable def transformed (P : Parts four → k[X]) (I : Parts four) :=
  ∑ J : Parts four, P J * (wedgeMatrix (X:k[X]) J I).det

theorem transpose_coeff (P : Parts four → k[X])
    (h : ∀ I, (P I).support ⊆ Ico 1 (partWeight I)) (i : Mode four) :
    (HW k four).vecMul (modesOf P) i = (transformed P i.1).coeff (17*i.2.val) := by
  rw [Matrix.vecMul,dotProduct,Fintype.sum_sigma,transformed,finset_sum_coeff]
  apply sum_congr rfl
  intro J _
  rw [supported_coeff (P J) (wedgeMatrix (X:k[X]) J i.1).det _ (h J)]
  rfl

theorem modesOf_eq_zero (P : Parts four → k[X])
    (h : ∀ I, (P I).support ⊆ Ico 1 (partWeight I)) (he : modesOf P = 0) : P = 0 := by
  funext I
  change P I = 0
  rw [supported_expansion _ _ (h I)]
  apply sum_eq_zero
  intro n hn
  have hh : (P I).coeff n = 0 := congrFun he ⟨I,n,hn⟩
  rw [hh,map_zero,zero_mul]

end Septic.HasseWitt
