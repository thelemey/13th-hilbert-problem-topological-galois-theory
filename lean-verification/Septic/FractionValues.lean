import Septic.QuadraticMap

/-! Записка 44, §7. От дроби из двух многочленов переходим
к стрелке на метках, включая случай степени не выше одного. -/
namespace Septic
open Polynomial
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {t z : Label → M} {P Q : F[X]}

def FractionValues (P Q : F[X]) (t z : Label → M) : Prop :=
  (∀ i, aeval (t i) Q ≠ 0) ∧ ∀ i, aeval (t i) Q*z i = aeval (t i) P

theorem FractionValues.quad (h : FractionValues P Q t z)
    (hp : P.natDegree ≤ 2) (hq : Q.natDegree ≤ 2) : QuadMap t z := by
  let c (A : F[X]) (j : ℕ) := algebraMap F M (A.coeff j)
  have he (A : F[X]) (ha : A.natDegree ≤ 2) (y : M) :
      aeval y A = c A 2*y^2+c A 1*y+c A 0 := by
    rw [aeval_eq_sum_range' (show A.natDegree < 3 by omega)]
    simp [Finset.sum_range_succ,Algebra.smul_def,c]
    ring
  refine ⟨c P 2,c P 1,c P 0,c Q 2,c Q 1,c Q 0,fun i => ?_,fun i => ?_⟩
  · rw [← he Q hq]; exact h.1 i
  · rw [← he Q hq,← he P hp]; exact h.2 i

theorem FractionValues.linear (h : FractionValues P Q t z)
    (hz : Function.Injective z) (hp : P.natDegree ≤ 1) (hq : Q.natDegree ≤ 1) :
    ProjectivePair t z := by
  let c (A : F[X]) (j : ℕ) := algebraMap F M (A.coeff j)
  have he (A : F[X]) (ha : A.natDegree ≤ 1) (y : M) :
      aeval y A = c A 1*y+c A 0 := by
    rw [aeval_eq_sum_range' (show A.natDegree < 2 by omega)]
    simp [Finset.sum_range_succ,Algebra.smul_def,c,add_comm]
  have hn (i) : c Q 1*t i+c Q 0 ≠ 0 := by rw [← he Q hq]; exact h.1 i
  have hh (i) : z i = fractional (c P 1) (c P 0) (c Q 1) (c Q 0) (t i) := by
    rw [fractional,eq_div_iff (hn i),mul_comm,← he Q hq,← he P hp]
    exact h.2 i
  refine ProjectivePair.fraction ?_ hn hh
  intro hd
  have hu := fractional_difference (A := c P 1) (B := c P 0) (hn 0) (hn 1)
  rw [← hh,← hh,hd,zero_mul] at hu
  exact mul_ne_zero (mul_ne_zero (hn 0) (hn 1))
    (sub_ne_zero.mpr (hz.ne (by decide : (0 : Label) ≠ 1))) hu

end Septic
