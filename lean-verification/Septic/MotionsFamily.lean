import Septic.MotionsOperator
import Septic.DifferentialBasis

/-! Записка 61. §§2–3. Общая разреженная семья, область ненулевых коэффициентов и степени двух полиномов. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}

def parameters (f : M[X]) (m : ℕ) (i : Fin m) : M := f.coeff (i.val+1)

structure Family (k : Type) [Field k] [Algebra k M] (n m : ℕ) (f : M[X]) : Prop where
  pos : 0 < m
  lt : m < n
  base : f.coeff 0 = 1
  top : ∀ i, m < i → f.coeff i = if i = n then 1 else 0
  basis : IsTranscendenceBasis k (parameters f m)

theorem critical_coeff (f : M[X]) (n i : ℕ) :
    (critical n f).coeff i = ((i : M)-n) * f.coeff i := by
  rw [critical,coeff_sub,coeff_C_mul]
  cases i with
  | zero => rw [coeff_X_mul_zero,Nat.cast_zero];ring
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ];ring

namespace Family
variable (h : Family k n m f)
include h

theorem degree : f.natDegree = n := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [h.top i (h.lt.trans hi),if_neg hi.ne']
  exact le_natDegree_of_ne_zero (by rw [h.top n h.lt,if_pos rfl];exact one_ne_zero)

theorem nonzero {i : ℕ} (hi : 0 < i) (hl : i ≤ m) : f.coeff i ≠ 0 := by
  cases i with
  | zero => omega
  | succ j =>
    have ht : Transcendental k (f.coeff (j+1)) :=
      h.basis.1.transcendental (⟨j,by omega⟩ : Fin m)
    exact fun he => ht (he.symm ▸ isAlgebraic_zero)

theorem critical_degree [CharZero M] : (critical n f).natDegree = m := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [critical_coeff,h.top i hi]
    split <;> simp_all
  apply le_natDegree_of_ne_zero
  rw [critical_coeff]
  exact mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne h.lt.ne)) (h.nonzero h.pos le_rfl)

theorem critical_zero [CharZero M] : eval 0 (critical n f) ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero,critical_coeff,h.base,mul_one,Nat.cast_zero,zero_sub]
  exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (h.pos.trans h.lt).ne')

theorem diff_bound (D : Derivation k M M) : (diff D f).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_diff,h.top i hi]
  split <;> simp

theorem diff_zero (D : Derivation k M M) : eval 0 (diff D f) = 0 := by
  rw [← coeff_zero_eq_eval_zero,coeff_diff,h.base,Derivation.map_one_eq_zero]

theorem trivial [CharZero M] (hd : diff D f = 0) : D = 0 := by
  exact derivation_zero_of_basis h.basis D fun i => by
    change D (f.coeff (i.val+1)) = 0
    rw [← coeff_diff,hd,coeff_zero]

end Family

end Septic.Motions
