import Septic.ChangeSlope

/-! Записка 49, §4. Замена координат действует на группе точек.
Согласованы нуль, вертикальная прямая, хорда и касательная. -/
namespace Septic.Diagram.Pointed
open WeierstrassCurve Affine
open scoped Classical
variable {M : Type} [Field M] {W V : WeierstrassCurve M} {C : VariableChange M}
    {x y w t : M}

theorem change_addX (C : VariableChange M) (W : WeierstrassCurve M) (x w m : M) :
    (C • W).toAffine.addX (changeX C x) (changeX C w) ((m-C.s)/(C.u:M)) =
      changeX C (W.toAffine.addX x w m) := by
  simp only [addX,changeX,toAffine,variableChange_a₁,variableChange_a₂,Units.val_inv_eq_inv_val]
  have hu := C.u.ne_zero
  field_simp
  ring

theorem change_addY (C : VariableChange M) (W : WeierstrassCurve M) (x w y m : M) :
    (C • W).toAffine.addY (changeX C x) (changeX C w) (changeY C x y) ((m-C.s)/(C.u:M)) =
      changeY C (W.toAffine.addX x w m) (W.toAffine.addY x w y m) := by
  rw [addY,negAddY,change_addX,addY,negAddY,← change_negY]
  congr 1
  unfold changeX changeY
  have hu := C.u.ne_zero
  field_simp
  ring

theorem change_nonsingular [V.IsElliptic] (hc : C • W = V)
    (h : W.toAffine.Nonsingular x y) :
    V.toAffine.Nonsingular (changeX C x) (changeY C x y) := by
  rw [← equation_iff_nonsingular,← hc]
  exact change_equation C h.1

def sendPoint [V.IsElliptic] (hc : C • W = V) : W.toAffine.Point → V.toAffine.Point
  | .zero => .zero
  | .some h => .some (change_nonsingular hc h)

theorem send_add [V.IsElliptic] (hc : C • W = V) (P R : W.toAffine.Point) :
    sendPoint hc (P+R) = sendPoint hc P + sendPoint hc R := by
  cases P with
  | zero =>
    change sendPoint hc (0 + _) = 0 + _
    rw [zero_add,zero_add]
  | @some x y h =>
    cases R with
    | zero =>
      change sendPoint hc (_ + 0) = _ + 0
      rw [add_zero,add_zero]
    | @some w t g =>
      subst V
      have hv := change_vertical (x := x) (y := y) (w := w) (t := t) C W
      by_cases he : x = w ∧ y = W.toAffine.negY w t
      · rw [Point.add_of_Y_eq he.1 he.2]
        change (0 : (C • W).toAffine.Point) = Point.some _ + Point.some _
        rw [Point.add_of_Y_eq (hv.mpr he).1 (hv.mpr he).2]
      · rw [Point.add_some he]
        simp only [sendPoint,Point.add_some (hv.not.mpr he),Point.some.injEq]
        rw [change_slope C h.1 g.1 he,change_addY,change_addX]
        exact ⟨rfl,rfl⟩

noncomputable def changeHom [V.IsElliptic] (hc : C • W = V) :
    W.toAffine.Point →+ V.toAffine.Point where
  toFun := sendPoint hc
  map_zero' := rfl
  map_add' := send_add hc

theorem send_injective [V.IsElliptic] (hc : C • W = V) : Function.Injective (changeHom hc) := by
  intro P R he
  change sendPoint hc P = sendPoint hc R at he
  cases P <;> cases R <;> simp only [sendPoint] at he
  · rfl
  · cases he
  · cases he
  · rw [Point.some.injEq] at he ⊢
    obtain ⟨hx,hy⟩ := he
    obtain rfl := changeX_injective C hx
    exact ⟨rfl,changeY_injective C _ hy⟩

theorem send_inverse [W.IsElliptic] [V.IsElliptic] (hc : C • W = V)
    (hi : C⁻¹ • V = W) (P : W.toAffine.Point) :
    changeHom hi (changeHom hc P) = P := by
  cases P with
  | zero => rfl
  | @some x y h =>
    change Point.some (change_nonsingular hi (change_nonsingular hc h)) = Point.some h
    rw [Point.some.injEq]
    simp only [changeY,changeX,VariableChange.inv_def,Units.val_inv_eq_inv_val]
    have hu := C.u.ne_zero
    constructor <;> field_simp <;> ring

noncomputable def changeEquiv [W.IsElliptic] [V.IsElliptic] (hc : C • W = V) :
    W.toAffine.Point ≃+ V.toAffine.Point :=
  AddEquiv.ofBijective (changeHom hc) ⟨send_injective hc,by
    have hi : C⁻¹ • V = W := by rw [← hc,inv_smul_smul]
    intro P
    exact ⟨changeHom hi P,send_injective hi (send_inverse hc hi (changeHom hi P))⟩⟩

end Septic.Diagram.Pointed
