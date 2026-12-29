import Septic.QuarterCurve
import Septic.CurveTwist
import Mathlib.FieldTheory.AlgebraicClosure

/-! Записка 49, §7. Непостоянство абсциссы сохраняется при удвоении.
Используем моническое уравнение для абсциссы половины точки. -/
namespace Septic.Twist
open Polynomial IntermediateField WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M] {x y u w : M}

theorem avoids_cubic (hx : Transcendental F x) (hu : IsAlgebraic F u) :
    x^3+3*u*x+2*u ≠ 0 := by
  let S := algebraicClosure F M
  let a : S := ⟨_,mem_algebraicClosure_iff.mpr hu⟩
  let P : S[X] := X^3+C (3*a)*X+C (2*a)
  have hn : P ≠ 0 := by
    intro he
    have hh := congrArg (fun p : S[X] => p.coeff 3) he
    simp [P,coeff_X_pow] at hh
  intro he
  apply hx.extendScalars S
  refine ⟨P,hn,?_⟩
  simp only [P,map_add,map_mul,map_pow,aeval_X,aeval_C,map_ofNat]
  exact he

theorem avoids_quartic (hx : Transcendental F x) (hu : IsAlgebraic F u)
    (hw : IsAlgebraic F w) :
    x^4-4*w*x^3-6*u*x^2-(16*u+12*u*w)*x+(9*u^2-8*u*w) ≠ 0 := by
  let S := algebraicClosure F M
  let a : S := ⟨_,mem_algebraicClosure_iff.mpr hu⟩
  let b : S := ⟨_,mem_algebraicClosure_iff.mpr hw⟩
  let P : S[X] := X^4-C (4*b)*X^3-C (6*a)*X^2-C (16*a+12*a*b)*X+C (9*a^2-8*a*b)
  have hn : P ≠ 0 := by
    intro he
    have hh := congrArg (fun p : S[X] => p.coeff 4) he
    simp only [P,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at hh
    norm_num at hh
  intro he
  apply hx.extendScalars S
  refine ⟨P,hn,?_⟩
  simp only [P,map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C,map_ofNat]
  exact he

variable [CharZero M]

theorem short_double (hu : IsAlgebraic F u) (hx : Transcendental F x)
    (h : (short u).toAffine.Nonsingular x y) :
    ∃ (x' y' : M) (h' : (short u).toAffine.Nonsingular x' y'), Transcendental F x' ∧
      Point.some h + Point.some h = Point.some h' := by
  have he : y^2 = x^3+3*u*x+2*u := by
    simpa [equation_iff,short,toAffine] using h.1
  have hy : y ≠ 0 := fun h0 => avoids_cubic hx hu (by rw [← he,h0]; ring)
  have hn : y ≠ (short u).toAffine.negY x y := by
    simp only [negY,toAffine,short]
    intro he'
    apply mul_ne_zero (show (2 : M) ≠ 0 by norm_num) hy
    linear_combination he'
  rw [Point.add_self_of_Y_ne hn]
  refine ⟨_,_,_,?_,rfl⟩
  rw [slope_of_Y_ne rfl hn]
  simp only [addX,negY,toAffine,short,zero_mul,mul_zero,add_zero,sub_zero,sub_neg_eq_add]
  intro hw
  apply avoids_quartic hx hu hw
  let w := ((3*x^2+3*u)/(y+y))^2-x-x
  have hh : (w+2*x)*(2*y)^2 = (3*x^2+3*u)^2 := by
    unfold w
    rw [← two_mul y]
    field_simp
    ring
  change x^4-4*w*x^3-6*u*x^2-(16*u+12*u*w)*x+(9*u^2-8*u*w) = 0
  linear_combination 4*(w+2*x)*he - hh

end Septic.Twist
