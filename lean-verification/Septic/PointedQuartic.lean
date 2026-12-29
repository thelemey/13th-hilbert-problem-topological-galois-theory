import Septic.QuarticElliptic

/-! Записка 49, §4. Модель над полем определения восьмой точки.
Переносим её первую координату в нуль. Не нужно присоединять
корень квартики, чтобы получить кубику над полем разметки. -/
namespace Septic.Diagram
open WeierstrassCurve
variable {R : Type} [CommRing R] {M : Type} [Field M] {Q : Quartic M}

def pointed (Q : Quartic R) : WeierstrassCurve R :=
  ⟨0,Q 2,0,Q 3*Q 1 - 4*Q 4*Q 0,
    Q 3^2*Q 0 + Q 4*Q 1^2 - 4*Q 4*Q 2*Q 0⟩

theorem pointed_c4 (P : Quartic R) : (pointed P).c₄ = 16 * invariantI P := by
  simp [c₄,b₂,b₄,pointed,invariantI]
  ring

theorem pointed_c6 (P : Quartic R) : (pointed P).c₆ = 32 * invariantJ P := by
  simp [c₆,b₂,b₄,b₆,pointed,invariantJ]
  ring

theorem pointed_delta (P : Quartic R) :
    1728 * (pointed P).Δ = 1024 * jDen P := by
  rw [c_relation,pointed_c4,pointed_c6,jDen]
  ring

theorem pointed_elliptic [CharZero M] (h : jDen Q ≠ 0) : (pointed Q).IsElliptic := by
  have hn : 1728 * (pointed Q).Δ ≠ 0 := by
    rw [pointed_delta]
    exact mul_ne_zero (by norm_num) h
  exact ⟨isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hn)⟩

theorem pointed_j [CharZero M] (h : jDen Q ≠ 0) [(pointed Q).IsElliptic] :
    (pointed Q).j = jInvariant Q := by
  have hn := (pointed Q).isUnit_Δ.ne_zero
  rw [j,Units.val_inv_eq_inv_val,coe_Δ',pointed_c4,jInvariant]
  field_simp
  linear_combination -(4 : M) * invariantI Q ^ 3 * pointed_delta Q

theorem pointed_shift [CharZero M] (h : jDen Q ≠ 0) (r : M) :
    letI := pointed_elliptic (show jDen (shiftQ Q r) ≠ 0 by rwa [shift_den])
    (pointed (shiftQ Q r)).j = jInvariant Q := by
  letI := pointed_elliptic (show jDen (shiftQ Q r) ≠ 0 by rwa [shift_den])
  rw [pointed_j (by rwa [shift_den]),jInvariant,shift_I,shift_den]
  rfl

namespace Pointed

def lead (Q : Quartic R) (u : R) := u^2 - 4 * Q 4 * Q 0

def middle (Q : Quartic R) (u : R) := Q 1 * u + 2 * Q 3 * Q 0

def relation (Q : Quartic R) (x u : R) :=
  lead Q u*x^2 - 2*middle Q u*x + (Q 1)^2 - 4*Q 0*(u+Q 2)

theorem quartic_identity (P : Quartic R) (x u : R) :
    (u*x^2 - P 1*x - 2*P 0)^2 - 4*P 0*quarticAt P x = x^2 * relation P x u := by
  unfold relation lead middle quarticAt
  ring

theorem cubic_identity (P : Quartic R) (x u : R) :
    (lead P u*x-middle P u)^2 -
      4*P 0*(u^3+(pointed P).a₂*u^2+(pointed P).a₄*u+(pointed P).a₆) =
        lead P u * relation P x u := by
  simp only [pointed,relation,lead,middle]
  ring

end Pointed
end Septic.Diagram
