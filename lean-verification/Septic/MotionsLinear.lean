import Septic.MotionsFamily

/-! Записка 61. §3. Линейность по направлению и оценка степени в (2). -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}

noncomputable def linearFlow (k : Type) [Field k] [Algebra k M] (n : ℕ) (f P : M[X]) :
    Derivation k M M →ₗ[M] M[X] where
  toFun D := flow D n f P
  map_add' D E := by
    have hh (A : M[X]) : diff (D+E) A = diff D A + diff E A := map_add (coefficients k A) _ _
    simp only [flow_apply,hh]
    ring
  map_smul' c D := by
    have hh (A : M[X]) : diff (c • D) A = c • diff D A := map_smul (coefficients k A) _ _
    simp only [flow_apply,hh,RingHom.id_apply,smul_eq_C_mul]
    ring

theorem Family.flow_bound [CharZero M] (h : Family k n m f) (D : Derivation k M M)
    (P : M[X]) : (flow D n f P).natDegree ≤ m + P.natDegree := by
  rw [flow_apply]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le_of_le h.critical_degree.le (diff_degree D P)
  by_cases hp : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hp,derivative_C,mul_zero,natDegree_zero]
    exact Nat.zero_le _
  have ht := natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_X (R:=M)).le
    (h.diff_bound D)) (natDegree_derivative_le P)
  exact ht.trans (by omega)

end Septic.Motions
