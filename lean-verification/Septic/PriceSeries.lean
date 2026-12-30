import Septic.PriceCoefficientBound

/-! Записка 58. §2. Раскрытие полиномиальной комбинации по коэффициентам. -/
namespace Septic.Price
open MvPolynomial Finset Module
open scoped Classical
variable {k D ι J : Type} [Field k] [Field D] [Algebra k D] [Fintype J]
    {V W : Submodule k D} {p : MvPolynomial ι D}

noncomputable def series (c : J → MvPolynomial ι k) (u : J → D) :=
  ∑ i, MvPolynomial.map (algebraMap k D) (c i) * C (u i)

theorem series_coeff (c : J → MvPolynomial ι k) (u : J → D) (t : ι →₀ ℕ) :
    coeff t (series c u) = ∑ i, coeff t (c i) • u i := by
  rw [series,coeff_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm,coeff_C_mul,coeff_map,Algebra.smul_def,mul_comm]

theorem series_mem (c : J → MvPolynomial ι k) (u : J → D) (hu : ∀ i, u i ∈ V)
    (t : ι →₀ ℕ) : coeff t (series c u) ∈ V := by
  rw [series_coeff]
  exact Submodule.sum_mem _ (fun i _ => V.smul_mem _ (hu i))

theorem series_zero {u : J → D} (hu : LinearIndependent k u)
    {c : J → MvPolynomial ι k} (h : series c u = 0) : ∀ i, c i = 0 := by
  intro i
  apply MvPolynomial.ext
  intro t
  have he := series_coeff c u t
  rw [h,coeff_zero] at he
  rw [coeff_zero]
  exact Fintype.linearIndependent_iff.mp hu (fun j => coeff t (c j)) he.symm i

end Septic.Price
