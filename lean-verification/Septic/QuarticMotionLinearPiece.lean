import Septic.QuarticMotionSeriesPoint
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-! Записка 62. §9. Явная формула компоненты степени один. -/
namespace Septic.QuarticMotion
open MvPowerSeries
open scoped Classical ENat
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {τ : R →ₐ[k] MvPowerSeries (Fin 3) k} {e : R →ₐ[k] k}
  {l : MvPolynomial (Fin 3) k →ₐ[k] R} {n : ℕ} {a b : R}

theorem degree_one_three {d : Fin 3 →₀ ℕ} (h : d.degree = 1) :
    ∃ i : Fin 3, d = Finsupp.single i 1 := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_three] at h
  have hh : (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0) ∨
      (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1) := by omega
  rcases hh with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · refine ⟨0,?_⟩
    ext i
    fin_cases i <;> simp [a,b,c]
  · refine ⟨1,?_⟩
    ext i
    fin_cases i <;> simp [a,b,c]
  refine ⟨2,?_⟩
  ext i
  fin_cases i <;> simp [a,b,c]

theorem piece_linear (f : MvPowerSeries (Fin 3) k) :
    piece 1 f = ∑ i, MvPolynomial.C (coeff (Finsupp.single i 1) f) * MvPolynomial.X i := by
  ext d
  rw [← MvPolynomial.coeff_coe,piece_coe,coeff_homogeneousComponent,MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X']
  by_cases hd : d.degree = 1
  · obtain ⟨j,rfl⟩ := degree_one_three hd
    rw [if_pos hd,Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Finsupp.single_left_inj (one_ne_zero : (1:ℕ) ≠ 0),hi]
    simp
  rw [if_neg hd,Finset.sum_eq_zero]
  intro i _
  have hn : d ≠ Finsupp.single i 1 := by
    rintro rfl
    simp at hd
  simp [Ne.symm hn]

end Septic.QuarticMotion
