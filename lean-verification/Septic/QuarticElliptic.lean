import Septic.QuarticShift
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic

/-! Записка 47. Сопоставление инвариантов I и J с c₄ и c₆
эллиптической кривой в Mathlib. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R] {M : Type} [Field M] {Q : Quartic M} {r : M}
open WeierstrassCurve

def cubicModel (P : Quartic R) : WeierstrassCurve R :=
  ⟨0,P 2,0,P 1 * P 3,P 0 * P 3 ^ 2⟩

theorem cubic_c4 {P : Quartic R} (ht : P 4 = 0) : (cubicModel P).c₄ = 16 * invariantI P := by
  simp [c₄,b₂,b₄,cubicModel,invariantI,ht]
  ring

theorem cubic_c6 {P : Quartic R} (ht : P 4 = 0) : (cubicModel P).c₆ = 32 * invariantJ P := by
  simp [c₆,b₂,b₄,b₆,cubicModel,invariantJ,ht]
  ring

theorem cubic_delta {P : Quartic R} (ht : P 4 = 0) :
    1728 * (cubicModel P).Δ = 1024 * jDen P := by
  rw [c_relation,cubic_c4 ht,cubic_c6 ht,jDen]
  ring

theorem cubic_elliptic [CharZero M] (ht : Q 4 = 0) (h : jDen Q ≠ 0) :
    (cubicModel Q).IsElliptic := by
  have hn : 1728 * (cubicModel Q).Δ ≠ 0 := by
    rw [cubic_delta ht]
    exact mul_ne_zero (by norm_num) h
  exact ⟨isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hn)⟩

theorem cubic_invariant [CharZero M] (ht : Q 4 = 0) (h : jDen Q ≠ 0) :
    letI := cubic_elliptic ht h
    (cubicModel Q).j = jInvariant Q := by
  letI := cubic_elliptic ht h
  have hn := (cubicModel Q).isUnit_Δ.ne_zero
  rw [j,Units.val_inv_eq_inv_val,coe_Δ',cubic_c4 ht,jInvariant]
  field_simp
  linear_combination -(4: M) * invariantI Q ^ 3 * cubic_delta ht

theorem cubic_equation (ht : Q 4 = 0) (hn : Q 3 ≠ 0) (x y : M) :
    (cubicModel Q).toAffine.Equation (Q 3*x) (Q 3*y) ↔ y^2 = quarticAt Q x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [cubicModel,toAffine,quarticAt,ht]
  constructor <;> intro he
  · apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination he
  · linear_combination Q 3 ^ 2 * he

end Septic.Diagram
