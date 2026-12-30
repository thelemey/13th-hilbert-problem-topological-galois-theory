import Septic.MotionsProjective

/-! Записка 61. §8. Однородная подстановка пары линейных многочленов с контролем степени и значения в бесконечности. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {d : ℕ}
variable {a b c e : M} {i j l : Fin n}
variable {Ω : Type} [Field Ω] [Algebra M Ω]

noncomputable def pull (d : ℕ) (P A B : M[X]) :=
  ∑ r ∈ Finset.range (d+1), C (P.coeff r) * A^r * B^(d-r)

theorem pull_degree (d : ℕ) (P : M[X]) (ha : R.natDegree ≤ 1) (hb : L.natDegree ≤ 1) :
    (pull d P R L).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro r hr
  have ht := natDegree_mul_le_of_le
    (natDegree_mul_le_of_le (natDegree_C (a:=P.coeff r)).le (natDegree_pow_le_of_le r ha))
    (natDegree_pow_le_of_le (d-r) hb)
  rw [Finset.mem_range] at hr
  exact ht.trans (by omega)

theorem pull_finite (hp : P.natDegree ≤ d) (z : Ω) (hb : aeval z L ≠ 0) :
    aeval z (pull d P R L) = (aeval z L)^d * aeval (aeval z R / aeval z L) P := by
  rw [pull,map_sum,aeval_eq_sum_range' (Nat.lt_succ_of_le hp),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  have h : r ≤ d := by omega
  rw [map_mul,map_mul,aeval_C,map_pow,map_pow,Algebra.smul_def,div_pow,
    ← Nat.sub_add_cancel h,pow_add,Nat.add_sub_cancel]
  field_simp [hb]

theorem pull_infinite (P R : M[X]) (d : ℕ) {z : Ω} (hb : aeval z L = 0) :
    aeval z (pull d P R L) = algebraMap M Ω (P.coeff d) * (aeval z R)^d := by
  rw [pull,map_sum,Finset.sum_eq_single d]
  · rw [map_mul,map_mul,aeval_C,map_pow,map_pow,Nat.sub_self,pow_zero,mul_one]
  · intro r hr he
    rw [Finset.mem_range] at hr
    rw [map_mul,map_pow,hb,zero_pow (show d-r ≠ 0 by omega),mul_zero]
  · simp

end Septic.Motions
