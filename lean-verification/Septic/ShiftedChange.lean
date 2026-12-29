import Septic.DifferenceTest
import Septic.ChangeGroup

/-! Записка 49, §6. Описание проекции через сдвиг не зависит от
выбора модели Вейерштрасса. -/
namespace Septic.Cubic
open WeierstrassCurve Affine Quarter Diagram.Pointed
open scoped Classical
variable {M : Type} [Field M] {W V : WeierstrassCurve M} [W.IsElliptic] [V.IsElliptic]
    {C : VariableChange M} {P : Label → W.toAffine.Point} {x : Label → M}

theorem Shifted.change (hc : C • W = V) (hp : Shifted P x) :
    Shifted (fun i => changeEquiv hc (P i)) x := by
  obtain ⟨A,y,hy,he⟩ := hp
  refine ⟨changeEquiv hc A,changeX C ∘ y,hy.trans ?_,?_⟩
  · refine ⟨1,-C.r,0,(C.u:M)^2,by simp,fun i => ?_⟩
    simp only [Function.comp_apply,changeX,zero_mul,zero_add,one_mul,← sub_eq_add_neg]
    exact mul_div_cancel₀ _ (pow_ne_zero 2 C.u.ne_zero)
  · intro i
    change axis (changeEquiv hc (P i)-changeEquiv hc A) = _
    rw [← map_sub]
    have hx : axis (P i-A) = some (y i) := he i
    have hh (T : W.toAffine.Point) :
        axis (changeEquiv hc T) = Option.map (changeX C) (axis T) := by
      cases T <;> rfl
    rw [hh,hx]
    rfl

end Septic.Cubic
