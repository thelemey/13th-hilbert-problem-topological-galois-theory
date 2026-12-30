import Septic.QuarticMotionPolynomial
import Septic.QuarticMotionFlat

/-! Записка 62. §5. Моническая нормировка произвольного образующего степени четыре. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open IntermediateField
variable {K E : IntermediateField k M} {L : IntermediateField K M} {a b z u v : M}

theorem monic_quartic (hd : P.natDegree = 4) :
    ∃ r d u v w : M, r ≠ 0 ∧ P = C r * quartic u v w + C d := by
  let r := P.coeff 4
  have hn : r ≠ 0 := by
    unfold r
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree))
  let Q := quartic (P.coeff 3 / r) (P.coeff 2 / r) (P.coeff 1 / r)
  refine ⟨r,P.coeff 0,_,_,_,hn,show P = C r * Q + C (P.coeff 0) from ?_⟩
  ext n
  by_cases h : n ≤ 4
  · interval_cases n <;> norm_num [Q,quartic,poly,coeff_C_mul,coeff_X_pow,coeff_X,
      coeff_one,mul_div_cancel₀ _ hn] <;> first | rfl | exact (mul_div_cancel₀ _ hn).symm
  have hh : (C r * Q + C (P.coeff 0)).natDegree ≤ 4 :=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (quartic_degree ..).le) (by simp))
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),
    coeff_eq_zero_of_natDegree_lt (by omega : (C r * Q + C (P.coeff 0)).natDegree < n)]

theorem remove_affine {r t : M} (h : Flat D (values x (C r * P + C t))) (hr : r ≠ 0) :
    Flat D (values x P) := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨(a*r-D r)/r,(a*t+b-D t)/r,fun i => ?_⟩
  have hh := h i
  simp only [values,eval_add,eval_mul,eval_C,map_add,D.leibniz,smul_eq_mul] at hh
  unfold values
  apply mul_left_cancel₀ hr
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hr,mul_div_cancel₀ _ hr]
  linear_combination hh

end Septic.QuarticMotion
