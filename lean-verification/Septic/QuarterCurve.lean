import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Записка 49, §3. Модель Вейерштрасса для уравнения (2).
Параметр b равен 4/(1-d). При b ≠ 0,4 точка (b,-b²) имеет
точный порядок четыре в группе точек Mathlib. -/
namespace Septic.Quarter
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
variable {F : Type} [Field F]

def curve (b : F) : WeierstrassCurve F :=
  ⟨0,b^2-2*b,0,b^2,0⟩

theorem delta (b : F) : (curve b).Δ = 16*b^7*(b-4) := by
  simp only [Δ,b₂,b₄,b₆,b₈,curve]
  ring

theorem c4 (b : F) : (curve b).c₄ = 16*b^2*((b-2)^2-3) := by
  simp only [c₄,b₂,b₄,curve]
  ring

variable [CharZero F] {b : F}

theorem elliptic (hb : b ≠ 0) (h4 : b ≠ 4) : (curve b).IsElliptic := by
  constructor
  rw [delta]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hb)) (sub_ne_zero.mpr h4))

omit [CharZero F] in
theorem j_relation (b : F) [(curve b).IsElliptic] :
    (curve b).j * (16*b^7*(b-4)) = (16*b^2*((b-2)^2-3))^3 := by
  rw [← delta,← c4,j,← coe_Δ']
  rw [mul_right_comm,Units.inv_mul,one_mul]

omit [CharZero F] in
theorem affine_iff (b X Z : F) : (curve b).toAffine.Equation X Z ↔
    Z^2 - b^2 * X^2 = X*(X-b)^2 := by
  rw [equation_iff]
  simp only [curve,toAffine]
  constructor <;> intro h <;> linear_combination h

omit [CharZero F] in
theorem marked (b : F) [(curve b).IsElliptic] :
    (curve b).toAffine.Nonsingular b (-(b^2)) := by
  rw [← equation_iff_nonsingular,affine_iff]
  ring

def point (b : F) [(curve b).IsElliptic] : (curve b).toAffine.Point :=
  .some (marked b)

open scoped Classical

theorem double (hb : b ≠ 0) [(curve b).IsElliptic] :
    ∃ h : (curve b).toAffine.Nonsingular 0 0, point b + point b = .some h := by
  have hn : -(b^2) ≠ (curve b).toAffine.negY b (-(b^2)) := by
    simp only [negY,curve,toAffine]
    intro he
    apply mul_ne_zero (show (2 : F) ≠ 0 by norm_num) (pow_ne_zero 2 hb)
    linear_combination -he
  have hs : (curve b).toAffine.slope b b (-(b^2)) (-(b^2)) = -b := by
    rw [slope_of_Y_ne rfl hn,div_eq_iff (sub_ne_zero.mpr hn)]
    simp only [negY,curve,toAffine]
    ring
  have hz : (curve b).toAffine.Nonsingular 0 0 := by
    rw [← equation_iff_nonsingular,affine_iff]
    ring
  refine ⟨hz,?_⟩
  unfold point
  rw [Point.add_self_of_Y_ne hn,Point.some.injEq]
  rw [hs]
  simp only [addY,negAddY,addX,negY,curve,toAffine]
  constructor <;> ring

theorem order_four (hb : b ≠ 0) [(curve b).IsElliptic] :
    addOrderOf (point b) = 4 := by
  obtain ⟨hz,h⟩ := double hb
  apply addOrderOf_eq_prime_pow (p := 2) (n := 1)
  · rw [pow_one,two_smul,h]
    exact Point.some_ne_zero hz
  · change (2 * 2) • point b = 0
    rw [mul_smul,two_smul,two_smul,h]
    apply Point.add_self_of_Y_eq
    simp [curve,negY,toAffine]

end
end Septic.Quarter
