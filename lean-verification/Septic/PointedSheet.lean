import Septic.PointedReflection
import Septic.ChangeGroup
import Septic.QuarterProjection
import Septic.PreparedFour

/-! Записка 49, §§6–7. Отождествляем параметр отражения первого
накрытия и точку, чьё учетверение движется на слое. -/
namespace Septic.Diagram.Pointed
open WeierstrassCurve Affine Quarter
open scoped Classical
variable {M : Type} [Field M] [CharZero M] {Q : Quartic M} {q x v : M}
    [(pointed Q).IsElliptic] {V : WeierstrassCurve M} [V.IsElliptic]
    {C : VariableChange M}

def sheet (hq : q^2 = Q 0) (hn : q ≠ 0) (hx : x ≠ 0) (hv : v^2 = quarticAt Q x) :
    (pointed Q).toAffine.Point :=
  Point.some ((equation_iff_nonsingular (W := pointed Q)).mp
    ((graph_image Q hn hx v).forward hq hn hx hv))

def mate (hq : q^2 = Q 0) (hn : q ≠ 0) : (pointed Q).toAffine.Point :=
  Point.some ((equation_iff_nonsingular (W := pointed Q)).mp (mate_point hq hn))

theorem sheet_sum (hq : q^2 = Q 0) (hn : q ≠ 0) (hx : x ≠ 0) (hv : v^2 = quarticAt Q x) :
    sheet hq hn hx hv + sheet hq hn hx (v := -v) (by rwa [neg_sq]) = mate hq hn :=
  (graph_image Q hn hx v).reflection (graph_image Q hn hx (-v)) hq hn hx hv
    ((equation_iff_nonsingular (W := pointed Q)).mp
      ((graph_image Q hn hx v).forward hq hn hx hv))
    ((equation_iff_nonsingular (W := pointed Q)).mp
      ((graph_image Q hn hx (-v)).forward hq hn hx (by rwa [neg_sq])))
    ((equation_iff_nonsingular (W := pointed Q)).mp (mate_point hq hn))

theorem sheet_reflect (hc : C • pointed Q = V) (hq : q^2 = Q 0) (hn : q ≠ 0)
    (hx : x ≠ 0) (hv : v^2 = quarticAt Q x) :
    changeEquiv hc (sheet hq hn hx (v := -v) (by rwa [neg_sq])) =
      changeEquiv hc (mate hq hn) - changeEquiv hc (sheet hq hn hx hv) := by
  rw [eq_sub_iff_add_eq,add_comm,← map_add,sheet_sum]

theorem sheet_fixed (hq : q^2 = Q 0) (hn : q ≠ 0) (hx : x ≠ 0) (hv : v^2 = quarticAt Q x) :
    sheet hq hn hx (v := -v) (by rwa [neg_sq]) = sheet hq hn hx hv ↔ v = 0 := by
  constructor
  · intro he
    unfold sheet at he
    rw [Point.some.injEq] at he
    have hu := (graph_image Q hn hx v).fst
    have hw := (graph_image Q hn hx (-v)).fst
    rw [he.1] at hw
    apply mul_left_cancel₀ (mul_ne_zero (show (4:M) ≠ 0 by norm_num) hn)
    linear_combination hw-hu
  · intro he
    subst v
    unfold sheet
    rw [Point.some.injEq,neg_zero]
    exact ⟨rfl,rfl⟩

theorem moving_reflection {k : Type} [Field k] [Algebra k M] {B : IntermediateField k M}
    (hc : C • pointed Q = V) (hq : q^2 = Q 0) (hn : q ≠ 0)
    (hm : MovingFourth B V (changeX C (mateX Q)) (changeY C (mateX Q) (mateY Q q))) :
    let R := changeEquiv hc (mate hq hn)
    (∀ x v : M, ∀ hx : x ≠ 0, ∀ hv : v^2 = quarticAt Q x,
      changeEquiv hc (sheet hq hn hx (v := -v) (by rwa [neg_sq])) =
        R - changeEquiv hc (sheet hq hn hx hv)) ∧
    ∃ a : M, axis ((4:ℕ) • R) = some a ∧ Transcendental B a := by
  intro R
  obtain ⟨ho,_,X,Y,h',ht,he⟩ := hm
  refine ⟨fun _ _ hx hv => sheet_reflect hc hq hn hx hv,X,?_,ht⟩
  change axis ((4:ℕ) • Point.some ho) = some X
  rw [he]
  rfl

end Septic.Diagram.Pointed
