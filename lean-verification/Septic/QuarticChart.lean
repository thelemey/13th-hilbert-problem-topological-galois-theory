import Septic.QuarticElliptic
import Septic.QuarticRoot

/-! Записка 47. Взаимно обратные рациональные карты
между двойным накрытием и уравнением Вейерштрасса. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R] {M : Type} [Field M] {Q : Quartic M} {r : M}
open WeierstrassCurve

def rootModel (Q : Quartic R) (r : R) := cubicModel (cubicChart Q r)

def toCubic (r m : M) (P : M × M) : M × M :=
  (m*(P.1-r)⁻¹,m*((P.1-r)⁻¹ ^ 2 * P.2))

def fromCubic (r m : M) (P : M × M) : M × M :=
  (r + m/P.1,m*P.2/P.1^2)

theorem from_to_cubic {m : M} (hm : m ≠ 0) {P : M × M} (hp : P.1-r ≠ 0) :
    fromCubic r m (toCubic r m P) = P := by
  ext <;> simp only [fromCubic,toCubic] <;> field_simp
  ring

theorem to_from_cubic {m : M} (r : M) (hm : m ≠ 0) {P : M × M} (hp : P.1 ≠ 0) :
    toCubic r m (fromCubic r m P) = P := by
  ext <;> simp only [fromCubic,toCubic,add_sub_cancel_left] <;> field_simp

theorem root_elliptic [CharZero M] (h : jDen Q ≠ 0) (hr : quarticAt Q r = 0) :
    (rootModel Q r).IsElliptic :=
  cubic_elliptic (cubic_top hr) (by rwa [cubic_den])

theorem root_j [CharZero M] (h : jDen Q ≠ 0) (hr : quarticAt Q r = 0) :
    letI := root_elliptic h hr
    (rootModel Q r).j = jInvariant Q :=
  (cubic_invariant (cubic_top hr) (by rwa [cubic_den])).trans (cubic_j Q r)

theorem root_equation (h : jDen Q ≠ 0) (hr : quarticAt Q r = 0)
    {P : M × M} (hp : P.1-r ≠ 0) :
    let Y := toCubic r (quarticD Q r) P
    (rootModel Q r).toAffine.Equation Y.1 Y.2 ↔ P.2^2 = quarticAt Q P.1 := by
  have he := cubic_equation (cubic_top hr) (cubic_third h hr) (P.1-r)⁻¹ ((P.1-r)⁻¹ ^ 2 * P.2)
  rw [cubic_value Q hp,mul_pow,← pow_mul,show 2*2 = (4:ℕ) from rfl,
    mul_right_inj' (pow_ne_zero _ (inv_ne_zero hp))] at he
  exact he

end Septic.Diagram
