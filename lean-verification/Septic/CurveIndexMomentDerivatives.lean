import Septic.CurveIndexMomentMinor
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Записка 04. §7 и записка 02, §2. Якобиан системы многочленов p₁,…,pₘ. -/
namespace Septic.CurveIndex
open Finset Equiv
open scoped Classical
variable {k : Type} [Field k] {m n : ℕ} {x : Fin n → k}
open MvPolynomial

noncomputable def powerForm (n : ℕ) (k : Type) [Field k] (j : ℕ) : MvPolynomial (Fin n) k :=
  ∑ i, X i ^ (j+1)

theorem power_eval (x : Fin n → k) (j : ℕ) :
    eval x (powerForm n k j) = ∑ i, x i ^ (j+1) := by
  simp [powerForm]

theorem power_partial (x : Fin n → k) (j : ℕ) (i : Fin n) :
    eval x (pderiv i (powerForm n k j)) = ((j:k)+1) * x i^j := by
  rw [powerForm,map_sum,sum_eq_single_of_mem i (mem_univ i)]
  · simp
  intro l _ hl
  rw [pderiv_pow,pderiv_X_of_ne hl,mul_zero]

noncomputable def gradients (x : Fin n → k) (m : ℕ) (j : Fin m) (i : Fin n) :=
  eval x (pderiv i (powerForm n k j.val))

theorem moment_jacobian [CharZero k] (hx : ∀ j : Fin m, ∑ i, x i ^ (j.val+1) = 0)
    (hn : ∃ i, x i ≠ 0) (r : Fin n) :
    ∃ p : Fin m ↪ Fin n, (∀ j, p j ≠ r ∧ x (p j) ≠ 0) ∧
      (Matrix.of fun i j : Fin m => gradients x m j (p i)).det ≠ 0 := by
  obtain ⟨p,hp,hu⟩ := pivots hx hn r
  refine ⟨p,hu,?_⟩
  simp only [gradients,power_partial]
  exact moment_minor_ne hp

end Septic.CurveIndex
