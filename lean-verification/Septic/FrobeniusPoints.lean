import Septic.FrobeniusAdjoints
import Septic.FrobeniusValues
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! Записка 54. §§4–5. Несингулярная модель и число рациональных точек вместе с точкой на бесконечности. -/
namespace Septic.Frobenius
open Ninety
open scoped Classical
variable {R : Type} [Field R] [CharP R 17] {u v t w y z : R}
open WeierstrassCurve Finset
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

def model (R : Type) [Field R] : WeierstrassCurve R := ⟨0,0,0,-35,98⟩

theorem delta_model (R : Type) [Field R] [CharP R 17] : (model R).Δ = 3 := by
  unfold Δ b₂ b₄ b₆ b₈ model
  dsimp only
  linear_combination -82643 * seventeen_eq_zero R

theorem elliptic (R : Type) [Field R] [CharP R 17] : (model R).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [delta_model]
  exact_mod_cast (show (↑(3:ℕ) : R) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff _ 17];decide)

omit [CharP R 17] in
theorem affine_iff (x y : R) :
    (model R).toAffine.Equation x y ↔ y^2 = x^3-35*x+98 := by
  rw [Affine.equation_iff]
  simp only [model,toAffine,zero_mul,add_zero,neg_mul,sub_eq_add_neg]

theorem model_iff (t w : R) :
    (model R).toAffine.Equation (7*t) (7*w) ↔ w^2 = cubic t := by
  rw [affine_iff,cubic]
  constructor
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero 2 (seven_ne R))
    linear_combination h
  · intro h
    linear_combination 7^2*h

private def affinePoints : Finset (F × F) :=
  univ.filter (fun p => p.2^2 = p.1^3-35*p.1+98)

set_option maxHeartbeats 950000 in
private theorem count : affinePoints.card = 17 := by decide +kernel

private theorem point_iff (x y : F) :
    (x,y) ∈ affinePoints ↔ (model F).toAffine.Nonsingular x y := by
  letI := elliptic F
  simp only [affinePoints,mem_filter,mem_univ,true_and,← affine_iff,
    Affine.equation_iff_nonsingular]

private def encode : (model F).toAffine.Point ≃ Option ↥affinePoints where
  toFun
    | .zero => none
    | .some (x:=x) (y:=y) h => some ⟨(x,y),(point_iff _ _).mpr h⟩
  invFun
    | none => .zero
    | some ⟨(x,y),h⟩ => .some ((point_iff x y).mp h)
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro (_|⟨⟨x,y⟩,h⟩) <;> rfl

theorem points : Nat.card (model F).toAffine.Point = 18 := by
  rw [Nat.card_congr encode,Nat.card_eq_fintype_card,Fintype.card_option,
    Fintype.card_coe,count]

end Septic.Frobenius
