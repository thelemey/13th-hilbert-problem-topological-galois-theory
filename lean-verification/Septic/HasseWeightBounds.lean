import Septic.HasseInterpolation
import Septic.HasseLogarithmic

/-! Записка 55. §4. Порядки мономов и двойственных коэффициентов. Оценка для любой общей границы величин семи корней. -/
namespace Septic.HasseWitt
open Finset Polynomial
open scoped Classical WithZero
variable {M : Type} [Field M] {y : Label → M} {v : Valuation M ℤᵐ⁰}
    {r : ℤᵐ⁰} (hy : ∀ i, v (y i) ≤ r)

namespace Interpolation

include hy

theorem factor_bound (s : Finset Label) (e : ℕ) :
    v ((factor y s).coeff e) ≤ r^(s.card-e) := by
  induction s using Finset.induction_on generalizing e with
  | empty =>
    cases e with
    | zero => simp [factor]
    | succ e =>
      rw [factor,prod_empty,coeff_eq_zero_of_natDegree_lt (by simp),map_zero]
      exact zero_le'
  | @insert i s hi ih =>
    rw [show factor y (insert i s) = (C (y i) - X) * factor y s from prod_insert hi,
      sub_mul,coeff_sub,coeff_C_mul,card_insert_of_notMem hi]
    apply v.map_sub_le
    · rw [map_mul]
      by_cases he : s.card < e
      · rw [coeff_eq_zero_of_natDegree_lt ((degree_factor y s).trans_lt he),map_zero,mul_zero]
        exact zero_le'
      have hn : s.card + 1 - e = s.card - e + 1 := by omega
      rw [hn,pow_succ']
      exact mul_le_mul' (hy i) (ih e)
    cases e with
    | zero => rw [coeff_X_mul_zero,map_zero];exact zero_le'
    | succ e => rw [coeff_X_mul,Nat.add_sub_add_right];exact ih e

theorem mon_bound (u : Index) : v (mon y u) ≤ r ^ weight u := by
  rw [mon,map_prod,weight,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro i _
  rw [map_pow]
  exact pow_le_pow_left' (hy i) _

theorem dual_bound (u : Index) : v (dual y u) ≤ r ^ (21 - weight u) := by
  have he : ∑ i, (Bound i - (u i).val) = 21 - weight u := by
    rw [sum_tsub_distrib univ (g:=fun i => (u i).val) (f:=Bound) (fun i _ => Nat.le_of_lt_succ (u i).isLt),total,weight]
  rw [dual,map_prod,← he,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun i _ => factor_bound hy (Ioi i) _

end Interpolation

end Septic.HasseWitt
