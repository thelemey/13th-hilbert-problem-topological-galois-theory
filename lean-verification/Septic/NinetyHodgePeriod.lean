import Septic.NinetyHodgeTrace

/-! Записка 52. §4. Квадратичная сумма и список весов на семицикле. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

open scoped Classical

def period (z : k) := -1 - 2*(z+z^2+z^4)
def weights7 : Row → ℕ := ![0,1,1,2,2,3,4,4,5,6]
def weights4 : Row → ℕ := ![0,0,1,1,1,2,2,3,3,3]
def weights2 : Row → ℕ := ![0,0,1,1,1,0,0,1,1,1]

theorem period_sq {z : k} (hz : IsPrimitiveRoot z 7) : period z ^ 2 = -7 := by
  have hh := hz.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at hh
  unfold period
  linear_combination 8*hh + 4*z*hz.pow_eq_one

theorem powers_mod {n : ℕ} {z : k} (hz : z^n = 1) (u : Row → ℕ) (a : ℕ) :
    ∑ i, (z^u i)^a = ∑ i, z^((u i*a)%n) := by
  refine sum_congr rfl fun i _ => ?_
  rw [← pow_mul]
  conv_lhs => rw [← Nat.mod_add_div (u i*a) n,pow_add,pow_mul,hz,one_pow,mul_one]

set_option maxHeartbeats 1500000 in
theorem period_powers [CharZero k] {z : k} (hz : IsPrimitiveRoot z 7) (a : Fin 7) :
    read (period z) (tr7 a) / 14 = ∑ i, (z^weights7 i)^a.val := by
  have hh : z^6 = -(∑ i ∈ Finset.range 6, z^i) := hz.pow_sub_one_eq (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at hh
  rw [powers_mod hz.pow_eq_one]
  fin_cases a <;> norm_num [period,read,tr7,weights7,Row,Fin.sum_univ_succ,hh] <;> ring

theorem even_two [CharZero k] (s : k) {x : k} (hx : IsPrimitiveRoot x 2) (a : Fin 2) :
    read s (tr4 ⟨2*a.val, by omega⟩) / 14 = ∑ i, (x^weights2 i)^a.val := by
  rw [hx.eq_neg_one_of_two_right]
  fin_cases a <;> norm_num [read,tr4,weights2,Row,Fin.sum_univ_succ]

theorem even_four [CharZero k] (s : k) {y : k} (hy : IsPrimitiveRoot y 4) (a : Fin 4) :
    read s (tr4 a) / 14 = ∑ i, (y^weights4 i)^a.val := by
  have hh : IsPrimitiveRoot (y^2) 2 := hy.pow_of_dvd (by decide) (by decide)
  have he := hh.eq_neg_one_of_two_right
  have he' : y^3 = -y := by rw [show (3:ℕ) = 2+1 from rfl,pow_succ,he,neg_one_mul]
  rw [powers_mod hy.pow_eq_one]
  fin_cases a <;> norm_num [read,tr4,weights4,Row,Fin.sum_univ_succ,he,he'] <;> ring

theorem costs : cost 2 1 weights2 = 4 ∧ cost 4 1 weights4 = 14 ∧ cost 7 2 weights7 = 27 := by
  decide +kernel

end Hodge

end Septic.Ninety
