import Septic.PointedInverse
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic

/-! Записка 49, §4. Однородная формула регулярна и в отмеченной точке.
Её значение в этой точке совпадает с нулём кривой Вейерштрасса. -/
namespace Septic.Diagram.Pointed
open WeierstrassCurve
open scoped WeierstrassCurve.Projective
variable {M : Type} [Field M] [CharZero M] {Q : Quartic M} {q x v : M}

def homogeneous (Q : Quartic M) (q x v : M) : Fin 3 → M :=
  let n := top Q q x v
  ![2*q*n*x,n^2-4*Q 4*Q 0*x^4-(Q 1*n+2*Q 3*Q 0*x^2)*x,2*q*x^3]

theorem origin (hq : q^2 = Q 0) (hn : q ≠ 0) :
    (pointed Q).toProjective.Nonsingular (homogeneous Q q 0 q) ∧
    homogeneous Q q 0 q ≈ ![0,1,0] := by
  have ht : top Q q 0 q = 4*q^2 := by rw [top,← hq]; ring
  have hu : IsUnit ((4*q^2)^2) := isUnit_iff_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))
  have he : homogeneous Q q 0 q = ((4*q^2)^2) • ![(0:M),1,0] := by
    funext i
    fin_cases i <;> simp [homogeneous,ht]
  have hs : (pointed Q).toProjective.Nonsingular (homogeneous Q q 0 q) := by
    rw [he,Projective.nonsingular_smul _ hu]
    exact Projective.nonsingular_zero
  exact ⟨hs,Projective.equiv_zero_of_Z_eq_zero hs (by simp [homogeneous])⟩

theorem finite_chart (Q : Quartic M) (hn : q ≠ 0) (hx : x ≠ 0) (v : M) :
    homogeneous Q q x v = (2*q*x^3) • ![(image Q q x v).1,(image Q q x v).2,1] := by
  funext i
  fin_cases i <;> simp [homogeneous,image,lead,middle] <;> field_simp

theorem finite_point [(pointed Q).IsElliptic] (hq : q^2 = Q 0) (hn : q ≠ 0)
    (hx : x ≠ 0) (hv : v^2 = quarticAt Q x) :
    (pointed Q).toProjective.Nonsingular (homogeneous Q q x v) ∧
    homogeneous Q q x v 2 ≠ 0 := by
  have hu : IsUnit (2*q*x^3) := isUnit_iff_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (by norm_num) hn) (pow_ne_zero _ hx))
  refine ⟨?_,hu.ne_zero⟩
  rw [finite_chart Q hn hx v,Projective.nonsingular_smul _ hu,Projective.nonsingular_some]
  exact (Affine.equation_iff_nonsingular (W := pointed Q)).mp
    ((graph_image Q hn hx v).forward hq hn hx hv)

end Septic.Diagram.Pointed
