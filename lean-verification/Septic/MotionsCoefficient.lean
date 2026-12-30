import Septic.MotionsStable
import Mathlib.RingTheory.Derivation.MapCoeffs

/-! Записка 61. §3. Дифференцирование коэффициентов, линейность по направлению и цепное правило. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}

noncomputable def diff (D : Derivation k M M) : Derivation ℤ M[X] M[X] :=
  letI : Differential M := ⟨D.restrictScalars ℤ⟩
  Differential.mapCoeffs

@[simp] theorem coeff_diff (D : Derivation k M M) (P : M[X]) (i : ℕ) :
    (diff D P).coeff i = D (P.coeff i) := rfl

@[simp] theorem diff_C (D : Derivation k M M) (c : M) : diff D (C c) = C (D c) := by
  letI : Differential M := ⟨D.restrictScalars ℤ⟩
  exact Differential.mapCoeffs_C _

@[simp] theorem diff_X (D : Derivation k M M) : diff D X = 0 := by
  letI : Differential M := ⟨D.restrictScalars ℤ⟩
  exact Differential.mapCoeffs_X

theorem diff_X_pow (D : Derivation k M M) (n : ℕ) : diff D (X^n) = 0 := by
  rw [Derivation.leibniz_pow,diff_X,smul_zero,smul_zero]

noncomputable def coefficients (k : Type) [Field k] [Algebra k M] (P : M[X]) :
    Derivation k M M →ₗ[M] M[X] where
  toFun D := diff D P
  map_add' D E := by ext i; simp
  map_smul' c D := by ext i; simp

theorem diff_eval (D : Derivation k M M) (x : M) (P : M[X]) :
    D (eval x P) = eval x (diff D P) + eval x P.derivative * D x := by
  letI : Differential M := ⟨D.restrictScalars ℤ⟩
  have he := Differential.deriv_aeval_eq x P
  simp only [coe_aeval_eq_eval] at he
  exact he

theorem diff_degree (D : Derivation k M M) (P : M[X]) :
    (diff D P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_diff,coeff_eq_zero_of_natDegree_lt hi,map_zero]

end Septic.Motions
