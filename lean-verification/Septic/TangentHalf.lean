import Septic.HalfTangent
import Septic.ShortMultiples

/-! Записка 49, §7. Деление пополам на короткой модели.
Касательная с заданной третьей точкой даёт нужную половину. -/
namespace Septic.Cubic
open WeierstrassCurve Affine Twist
open scoped Classical
variable {M : Type} [Field M] [CharZero M] [IsAlgClosed M] {W : WeierstrassCurve M}
    {d s e h l : M}

omit [IsAlgClosed M] in
theorem Tangent.double (ha : W.a₁ = 0) (hb : W.a₃ = 0) (t : Tangent W d s e h l)
    (hp : W.toAffine.Nonsingular e h) (hq : W.toAffine.Nonsingular d s) :
    Point.some hp + Point.some hp = -Point.some hq := by
  have hn : h ≠ W.toAffine.negY e h := by
    intro he
    apply mul_ne_zero (show (2:M) ≠ 0 by norm_num) t.nonzero
    simp only [negY,toAffine,ha,hb] at he
    linear_combination he
  have hs : W.toAffine.slope e e h h = l := by
    rw [slope_of_Y_ne rfl hn,div_eq_iff (sub_ne_zero.mpr hn)]
    simp only [negY,toAffine,ha,hb]
    have h' := t.deriv
    unfold gradient at h'
    linear_combination -h'
  rw [Point.add_self_of_Y_ne hn,Point.neg_some,Point.some.injEq,hs]
  have hx : W.toAffine.addX e e l = d := by
    simp only [addX,toAffine,ha]
    linear_combination t.first
  refine ⟨hx,?_⟩
  rw [addY,negAddY,hx,add_comm (l*(d-e)) h,← t.second]

theorem half [W.IsElliptic] (ha : W.a₁ = 0) (hb : W.a₃ = 0) (P : W.toAffine.Point) :
    ∃ Q : W.toAffine.Point, Q+Q = P := by
  cases P with
  | zero => exact ⟨0,add_zero _⟩
  | @some d s hq =>
    obtain ⟨e,h,l,_,t⟩ := tangent_exists ha hb ((on_iff ha hb).mp hq.1)
    have hp := (equation_iff_nonsingular (W := W)).mp ((on_iff ha hb).mpr t.onCurve)
    exact ⟨-Point.some hp,by rw [← neg_add,t.double ha hb hp hq,neg_neg]⟩

end Septic.Cubic
