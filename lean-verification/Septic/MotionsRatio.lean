import Septic.MotionsPolynomialPole
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Записка 61. §4. Равенство двух полиномиальных значений в противоположных координатах определяет точку с точностью до постоянного множителя. -/
namespace Septic.Motions
open Polynomial Finset Torus
open scoped Classical
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] {V : ValuationSubring Ω}
    {x y : Ω} {P Q : M[X]}

theorem ratio_algebraic (hx : x ≠ 0) (hy : y ≠ 0) (hp : 0 < P.natDegree)
    (hq : 0 < Q.natDegree) (he : aeval x P = aeval y P)
    (hf : aeval x⁻¹ Q = aeval y⁻¹ Q) : IsAlgebraic M (y / x) := by
  by_contra ht
  obtain ⟨V,j,hj,h0⟩ := parameter_place (show Transcendental M (y / x) from ht)
  have hc : ConstantUnits M V := constants_unit (j:=j) hj
  have hh := reduces_zero_iff.mp h0
  have hpx : 0 < V.valuation x := lt_of_le_of_ne zero_le' ((_root_.map_ne_zero _).mpr hx).symm
  rw [map_div₀,div_lt_one₀ hpx] at hh
  by_cases hu : 1 < V.valuation x
  · exact hh.ne (pole_compare hc hp he hu)
  have hv : V.valuation y < 1 := hh.trans_le (le_of_not_gt hu)
  have hpy : 0 < V.valuation y := lt_of_le_of_ne zero_le' ((_root_.map_ne_zero _).mpr hy).symm
  have hi : 1 < V.valuation y⁻¹ := by rw [map_inv₀,one_lt_inv₀ hpy];exact hv
  have hr := pole_compare hc hq hf.symm hi
  rw [map_inv₀,map_inv₀] at hr
  exact hh.ne (inv_injective hr.symm)

theorem scale_coeff (P : M[X]) (c : M) (i : ℕ) :
    (P.comp (C c * X)).coeff i = P.coeff i * c^i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,coeff_add,hp,hq,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← C_pow,
      ← mul_assoc,← C_mul,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,
      coeff_monomial,coeff_monomial]
    split <;> simp_all

theorem scaling_rigid (ht : Transcendental M x) {c : M} {d : ℕ}
    (h₁ : P.coeff d ≠ 0) (h₂ : P.coeff (d+1) ≠ 0)
    (he : aeval (algebraMap M Ω c * x) P = aeval x P) : c = 1 := by
  have hh : P.comp (C c * X) = P := by
    apply transcendental_iff_injective.mp ht
    rw [aeval_comp,map_mul,aeval_C,aeval_X,he]
  have h (i : ℕ) (hi : P.coeff i ≠ 0) : c^i = 1 := by
    apply mul_left_cancel₀ hi
    rw [← scale_coeff,hh,mul_one]
  simpa only [pow_succ,h d h₁,one_mul] using h (d+1) h₂

theorem opposite_polynomials (ht : Transcendental M x)
    (hx : x ≠ 0) (hy : y ≠ 0) (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree)
    (he : aeval x P = aeval y P) (hf : aeval x⁻¹ Q = aeval y⁻¹ Q)
    {d : ℕ} (h₁ : P.coeff d ≠ 0) (h₂ : P.coeff (d+1) ≠ 0) : y = x := by
  let T := algebraicClosure M Ω
  let c : T := ⟨y/x,mem_algebraicClosure_iff.mpr
    (ratio_algebraic hx hy hp hq he hf)⟩
  let f := algebraMap M T
  have hy' : algebraMap T Ω c * x = y := div_mul_cancel₀ _ hx
  have hh (i : ℕ) (hi : P.coeff i ≠ 0) : (P.map f).coeff i ≠ 0 := by
    rw [coeff_map]
    exact (_root_.map_ne_zero _).mpr hi
  have hm (u : Ω) : aeval u (P.map f) = aeval u P := by
    rw [aeval_def,eval₂_map,aeval_def]
    exact congrArg (fun j => eval₂ j u P) (IsScalarTower.algebraMap_eq M T Ω).symm
  have hc : c = 1 := scaling_rigid ht.algebraicClosure (hh _ h₁) (hh _ h₂)
    (by rw [hy',hm,hm,he])
  rw [hc,map_one,one_mul] at hy'
  exact hy'.symm

end Septic.Motions
