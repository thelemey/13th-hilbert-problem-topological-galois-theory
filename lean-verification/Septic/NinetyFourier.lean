import Septic.NinetyPermutation
import Septic.NinetyWedgeWeights

/-! Записка 52. Явный базис для циклов длин 4, 2 и 1. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical
variable {k : Type} [Field k]
open Equiv Equiv.Perm
variable {p q : Perm Label} {t : k} {j : Label → ℕ}

def fourCycle : Perm Label := swap 0 1 * swap 1 2 * swap 2 3 * swap 4 5

theorem fourCycle_apply (j : Label) : fourCycle j = ![1,2,3,0,5,4,6] j := by
  fin_cases j <;> decide

theorem fourCycle_order : orderOf fourCycle = 4 := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact orderOf_eq_prime_pow (p:=2) (n:=1)
    (by intro h; have := DFunLike.congr_fun h 0; contradiction)
    (by ext j; fin_cases j <;> decide)

theorem fourCycle_even : sign fourCycle = 1 := by
  simp [fourCycle]

def fourier (t : k) : Matrix Label Label k := !![
  1, 1, 1, 1, 0, 0, 0;
  1, t,-1,-t, 0, 0, 0;
  1,-1, 1,-1, 0, 0, 0;
  1,-t,-1, t, 0, 0, 0;
  0, 0, 0, 0, 1, 1, 0;
  0, 0, 0, 0, 1,-1, 0;
  0, 0, 0, 0, 0, 0, 1]

set_option maxHeartbeats 800000 in
theorem fourier_ne [CharZero k] (ht : t ≠ 0) : (fourier t).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr h
  have a := congrFun he 0
  have b := congrFun he 1
  have c := congrFun he 2
  have d := congrFun he 3
  have e := congrFun he 4
  have f := congrFun he 5
  have g := congrFun he 6
  simp [fourier,mulVec,dotProduct,Fin.sum_univ_succ] at a b c d e f g
  have h₀ : v 0 = 0 := by linear_combination (a + b + c + d)/4
  have h₁ : v 1 = 0 := by
    apply (mul_eq_zero.mp (show t * v 1 = 0 from by
      linear_combination (t*a + b - t*c - d)/4)).resolve_left ht
  have h₂ : v 2 = 0 := by linear_combination (a - b + c - d)/4
  have h₃ : v 3 = 0 := by
    apply (mul_eq_zero.mp (show t * v 3 = 0 from by
      linear_combination (t*a - b - t*c + d)/4)).resolve_left ht
  have h₄ : v 4 = 0 := by linear_combination (e+f)/2
  have h₅ : v 5 = 0 := by linear_combination (e-f)/2
  apply hv
  funext i
  fin_cases i <;> assumption

set_option maxHeartbeats 1500000 in
theorem fourier_rows (ht : t^2 = -1) (i j : Label) :
    fourier t i (fourCycle j) = t ^ fourList i * fourier t i j := by
  have ht' : t^3 = -t := by rw [pow_succ,ht,neg_one_mul]
  have h : t*t = -1 := (pow_two t).symm.trans ht
  rw [fourCycle_apply]
  fin_cases i <;> fin_cases j <;> simp [fourier,fourList,ht,ht',h]

theorem fourier_basis [CharZero k] (ht : IsPrimitiveRoot t 4) :
    SpectrumAt (permRep k fourCycle) t fourList := by
  have h : IsPrimitiveRoot (t^2) 2 := ht.pow_of_dvd (by decide) (by decide)
  refine ⟨fourier t,fourier_ne (ht.ne_zero (by decide)),?_⟩
  intro i j
  rw [mul_permRep,fourier_rows h.eq_neg_one_of_two_right]

end Septic.Ninety
