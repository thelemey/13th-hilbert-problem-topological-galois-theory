import Septic.VerticalDivisor

/-! Записка 49, §7. Разложение уравнения пересечения из формулы сложения Mathlib. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {p : F} {x y : M} {v : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine Diagram Deformation Twist InvariantForm Cubic
variable {o w : Place F M} {a b : F}
variable {s t c d e f : F} {u r : Place F M}

open Polynomial
local notation "j" => algebraMap F M

theorem on_short (ha : (model p).toAffine.Nonsingular a b) : OnModel p a b := by
  simpa [model,short,toAffine,OnModel] using (equation_iff ..).mp ha.1

theorem short_negative (a b : F) : (model p).toAffine.negY a b = -b := by
  simp [model,short,toAffine,negY]

theorem chord_second (ha : (model p).toAffine.Nonsingular a b) (hc : (model p).toAffine.Nonsingular c d)
    (hne : ¬(a = c ∧ b = (model p).toAffine.negY c d)) (hs : s = (model p).toAffine.slope a c b d) :
    d = s*c+(b-s*a) := by
  by_cases hx : a = c
  · have hy := Y_eq_of_Y_ne ha.1 hc.1 hx (fun he => hne ⟨hx,he⟩)
    rw [hx,hy]
    ring
  rw [hs,slope_of_X_ne hx]
  field_simp [sub_ne_zero.mpr hx]
  ring

theorem ModelField.chord_product (h : ModelField p x y)
    (ha : (model p).toAffine.Nonsingular a b) (hc : (model p).toAffine.Nonsingular c d)
    (hne : ¬(a = c ∧ b = (model p).toAffine.negY c d))
    (hs : s = (model p).toAffine.slope a c b d) (ht : t = b-s*a) (he : e = (model p).toAffine.addX a c s) :
    (y-(j s*x+j t))*(y+(j s*x+j t)) = (x-j a)*(x-j c)*(x-j e) := by
  have hh := addPolynomial_slope ha.1 hc.1 hne
  rw [← hs,← he] at hh
  have hu := congrArg (aeval x : F[X] →ₐ[F] M) hh
  simp only [addPolynomial,WeierstrassCurve.Affine.polynomial,
    eval_sub,eval_add,eval_pow,eval_mul,eval_C,eval_X,linePolynomial,
    model,short,toAffine,map_add,map_mul,map_sub,map_neg,map_pow,aeval_C,aeval_X,
    map_zero,map_ofNat,zero_mul,add_zero,eval_ofNat] at hu
  rw [ht,map_sub,map_mul]
  linear_combination h.equation - hu

end Septic.Pic
