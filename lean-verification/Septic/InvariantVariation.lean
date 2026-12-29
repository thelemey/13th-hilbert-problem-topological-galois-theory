import Septic.AlgebraicObstruction

/-! Записка 49, §7. Совместимость двух дифференцирований.
Если D X = cY на короткой кубике и δ коммутирует с D,
а c и его изменение постоянны вдоль D, то δu = 0. -/
namespace Septic.Deformation
open Polynomial
variable {k F M : Type} [Field k] [Field F] [Field M] [Algebra k M] [Algebra F M]
    [CharZero F] [CharZero M] [IsAlgClosed F] [IsAlgClosed M]
    {x y : M} {u b c e : F}

theorem invariant_variation (ht : Algebra.trdeg F M = 1) (hx : Transcendental F x)
    (D : Derivation F M M) (δ : Derivation k M M)
    (hc : c ≠ 0) (hy : y ≠ 0) (h₀ : u ≠ 0) (h₁ : u+1 ≠ 0)
    (he : y^2 = aeval x (cubic u)) (hD : D x = algebraMap F M c * y)
    (hd : D (δ x) = δ (D x)) (hu : δ (algebraMap F M u) = algebraMap F M b)
    (hl : δ (algebraMap F M c) = algebraMap F M e) : b = 0 := by
  let j := algebraMap F M
  have hn : j c ≠ 0 := (map_ne_zero_iff j j.injective).mpr hc
  let d := (j c*y)⁻¹ • D
  have hg (z : M) : d z = (j c*y)⁻¹ * D z := rfl
  have hdx : d x = 1 := by rw [hg,hD]; exact inv_mul_cancel₀ (mul_ne_zero hn hy)
  apply algebraic_obstruction (v := δ x) (l := e/c) ht hx d hdx h₀ h₁
  rw [hg,hd,hD,δ.leibniz,hl,smul_eq_mul,smul_eq_mul,cubic_derivative]
  have h : y^2 = x^3+3*j u*x+2*j u := by
    simpa only [cubic,map_add,map_mul,map_pow,aeval_X,aeval_C,map_ofNat] using he
  have H := congrArg δ h
  have h2 : δ 2 = 0 := by rw [show (2:M) = 1+1 by norm_num,map_add,δ.map_one_eq_zero,add_zero]
  have h3 : δ 3 = 0 := by rw [show (3:M) = 2+1 by norm_num,map_add,h2,δ.map_one_eq_zero,add_zero]
  change δ (j u) = j b at hu
  simp only [map_add,δ.leibniz,δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,h2,h3,hu] at H
  norm_num at H
  simp only [variation,map_add,map_mul,map_div₀,map_pow,aeval_X,aeval_C,map_ofNat,← he]
  change 2*y^2*((j c*y)⁻¹*(j c*δ y+y*j e))-(3*x^2+3*j u)*δ x =
    2*(j e/j c)*y^2+3*j b*x+2*j b
  field_simp
  linear_combination j c * H

end Septic.Deformation
