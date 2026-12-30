import Septic.TorusMonomialPlace
import Septic.ParameterPlace

/-! Записка 61. §4. Значение многочлена в полюсе и равенство главных порядков в одном слое. -/
namespace Septic.Motions
open Polynomial Finset Torus
open scoped Classical
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] {V : ValuationSubring Ω}
    {x y : Ω} {P Q : M[X]}

theorem polynomial_pole (hc : ConstantUnits M V) (hx : 1 < V.valuation x)
    (hp : P ≠ 0) : V.valuation (aeval x P) = V.valuation x ^ P.natDegree := by
  let f (i : ℕ) := algebraMap M Ω (P.coeff i) * x^i
  have he : aeval x P = ∑ i ∈ range (P.natDegree+1), f i := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_self _)]
    simp only [f,Algebra.smul_def]
  have hw : V.valuation (f P.natDegree) = V.valuation x ^ P.natDegree := by
    unfold f
    rw [map_mul,map_pow,
      hc (P.coeff P.natDegree) (leadingCoeff_ne_zero.mpr hp),one_mul]
  have hh : V.valuation (f P.natDegree) ≠ 0 := by
    rw [hw]
    exact pow_ne_zero _ (ne_of_gt (zero_lt_one.trans hx))
  rw [he,← hw]
  letI : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
  apply V.valuation.map_sum_eq_of_lt (mem_range.mpr (Nat.lt_succ_self _)) hh
  intro i hi
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hi
  have ht : i < P.natDegree := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hl))
    (fun h => hn (mem_singleton.mpr h))
  rw [hw]
  unfold f
  rw [map_mul,map_pow]
  by_cases hz : P.coeff i = 0
  · rw [hz,map_zero,map_zero,zero_mul]
    exact pow_pos (zero_lt_one.trans hx) _
  rw [hc _ hz,one_mul]
  exact pow_lt_pow_right₀ hx ht

theorem polynomial_integral (hc : ConstantUnits M V) (hx : V.valuation x ≤ 1) (P : M[X]) :
    V.valuation (aeval x P) ≤ 1 := by
  rw [V.valuation_le_one_iff,aeval_eq_sum_range' (Nat.lt_succ_self _)]
  refine V.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  refine V.mul_mem _ _ ?_ (V.pow_mem (V.mem_of_valuation_le_one _ hx) _)
  by_cases hz : P.coeff i = 0
  · rw [hz,map_zero]; exact V.zero_mem
  exact V.mem_of_valuation_le_one _ (hc _ hz).le

theorem pole_compare (hc : ConstantUnits M V) (hp : 0 < P.natDegree)
    (he : aeval x P = aeval y P) (hx : 1 < V.valuation x) : V.valuation y = V.valuation x := by
  have hn : P ≠ 0 := ne_zero_of_natDegree_gt hp
  have hv := polynomial_pole hc hx hn
  rw [he] at hv
  have hy : 1 < V.valuation y := by
    by_contra! h
    exact (one_lt_pow₀ hx hp.ne').not_ge (hv ▸ polynomial_integral hc h P)
  rw [polynomial_pole hc hy hn] at hv
  exact (pow_left_strictMonoOn₀ hp.ne').injOn (show 0 ≤ V.valuation y from zero_le')
    (show 0 ≤ V.valuation x from zero_le') hv

end Septic.Motions
