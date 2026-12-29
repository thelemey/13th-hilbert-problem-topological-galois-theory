import Septic.ShortSpeed
import Septic.CurveTwist

/-! Записка 49, §7. Инвариантная форма dx/y задаёт аддитивное
отображение всей группы точек, включая точки порядка два и нуль. -/
namespace Septic.InvariantForm
open WeierstrassCurve Affine
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {d : Derivation F M M} {x y r s m z w a b u v : M}

variable {W : WeierstrassCurve M}

noncomputable def rate (d : Derivation F M M) : W.toAffine.Point → M
  | .zero => 0
  | .some (x := x) (y := y) _ => d x/y

theorem Fixed.add (h : Fixed d W) (P Q : W.toAffine.Point) :
    rate d (P+Q) = rate d P + rate d Q := by
  cases P with
  | zero => change rate d ((0 : W.toAffine.Point)+Q) = 0 + rate d Q; rw [zero_add,zero_add]
  | @some x y hp =>
    cases Q with
    | zero => exact (add_zero (rate d (Point.some hp))).symm
    | @some r s hq =>
      by_cases hn : x = r ∧ y = W.toAffine.negY r s
      · rw [Point.add_of_Y_eq hn.1 hn.2]
        change (0:M) = d x/y + d r/s
        simp [hn.1,hn.2,negY,toAffine,h.a1,h.a3,div_neg]
      rw [Point.add_some hn]
      exact speed_eq (h.sum hp hq hn) (h.formula (nonsingular_add hp hq hn)).2

noncomputable def logMap (h : Fixed d W) : W.toAffine.Point →+ M where
  toFun := rate d
  map_zero' := rfl
  map_add' := h.add

theorem fixed_model (d : Derivation F M M) (p : F) : Fixed d ((Twist.model p).baseChange M) := by
  constructor <;> simp only [Twist.model,Twist.short,baseChange,WeierstrassCurve.map,map_zero,
    d.map_algebraMap]

end Septic.InvariantForm
