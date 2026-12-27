import Septic.HamiltonHessian

/-! Записка 44, §2. Гессиан коммутирует со сдвигами.
В случае полюса на бесконечности достаточно аффинной замены. -/
namespace Septic
open Polynomial Finset
variable {M : Type} [Field M] {x : Label → M}

theorem Hamilton.scale (h : Hamilton x) (c : M) : Hamilton (fun i => c*x i) := by
  obtain ⟨hu,hv,hw⟩ := h
  simp only [Hamilton,mul_pow,← mul_sum,hu,hv,hw,mul_zero,and_self]

theorem hessian_translate (P : M[X]) (a : M) :
    hessian7 (P.comp (X+C a)) = (hessian7 P).comp (X+C a) := by
  simp only [hessian7,derivative_comp,map_add,derivative_X,derivative_C,add_zero,one_mul,
    sub_comp,mul_comp,pow_comp,ofNat_comp]
  norm_num

theorem translate_points (x : Label → M) (a : M) :
    (sevenPolynomial (fun i => a+x i)).comp (X+C a) = sevenPolynomial x := by
  rw [sevenPolynomial,sevenPolynomial,pointsPolynomial,pointsPolynomial,Polynomial.prod_comp]
  apply prod_congr rfl
  intro i _
  rw [sub_comp,X_comp,C_comp,map_add]
  ring

theorem infinite_pole [CharZero M] {a b : M} (hb : b ≠ 0)
    (h : Hamilton (fun i => a+b*x i)) : (hessian7 (sevenPolynomial x)).natDegree ≤ 8 := by
  have he : (fun i => b⁻¹*(a+b*x i)) = fun i => b⁻¹*a+x i := by
    funext i
    rw [mul_add,inv_mul_cancel_left₀ hb]
  have hs := h.scale b⁻¹
  rw [he] at hs
  rw [← translate_points x (b⁻¹*a),hessian_translate,natDegree_comp,natDegree_X_add_C,mul_one]
  exact hamilton_hessian hs

end Septic
