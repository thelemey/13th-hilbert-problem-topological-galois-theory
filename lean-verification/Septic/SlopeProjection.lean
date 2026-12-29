import Septic.HalfTangent

/-! Записка 49, §6. Проекция из точки (d,s) на кубике равна
проекции по смене знака после сдвига на точку касания H и одной
дробно-линейной замены. Проверяем тождество на отмеченных точках. -/
namespace Septic.Cubic
open WeierstrassCurve Affine Quarter
open scoped Classical
variable {M : Type} [Field M] {W : WeierstrassCurve M} {d s e h l x y m : M}

theorem Tangent.product (t : Tangent W d s e h l)
    (hy : y^2 = cubicRhs W x) (hd : x ≠ d) (hm : m*(x-d) = y-s) :
    (m-l)*(y+h+l*(x-e)) = (x-e)^2 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hd)
  have he : (m-l)*(x-d) = y-(h+l*(x-e)) := by linear_combination hm - t.second
  rw [mul_right_comm,he]
  have ht := tangent_factor t.onCurve t.deriv t.first x
  rw [← hy] at ht
  linear_combination ht

theorem Tangent.slope (t : Tangent W d s e h l)
    (hy : y^2 = cubicRhs W x) (hd : x ≠ d) (hx : x ≠ e) (hm : m*(x-d) = y-s) :
    (m-l)*(((y+h)/(x-e))^2-W.a₂-x-e-e) = 2*h := by
  have hh : (y+h)^2-(x-e)^2*(W.a₂+x+2*e) = 2*h*(y+h+l*(x-e)) := by
    have hu := t.onCurve
    have hl := t.deriv
    unfold cubicRhs at hy hu
    unfold gradient at hl
    linear_combination hy - hu - (x-e)*hl
  have he : x-e ≠ 0 := sub_ne_zero.mpr hx
  have ha := t.product hy hd hm
  rw [div_pow]
  field_simp
  linear_combination (m-l)*hh + 2*h*ha

theorem shifted_of_slopes [CharZero M] [IsAlgClosed M] [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (hs : s^2 = cubicRhs W d)
    {X Y z r : Label → M} (hp : ∀ i, W.toAffine.Nonsingular (X i) (Y i))
    (hd : ∀ i, X i ≠ d) (he : ∀ i, (halves W d).eval (X i) ≠ 0)
    (hr : ProjectivePair z r) (hm : ∀ i, r i*(X i-d) = Y i-s) :
    Shifted (fun i => Point.some (hp i)) z := by
  obtain ⟨e,h,l,hz,t⟩ := tangent_exists h₁ h₃ hs
  have hh := (equation_iff_nonsingular (W := W)).mp ((on_iff h₁ h₃).mpr t.onCurve)
  let u (i) := ((Y i+h)/(X i-e))^2-W.a₂-X i-e
  have hx (i) : X i ≠ e := fun a => he i (a.symm ▸ hz)
  refine ⟨Point.some hh,u,hr.trans ?_,?_⟩
  · refine ⟨e,2*h-e*l,1,-l,?_,fun i => ?_⟩
    · convert neg_ne_zero.mpr (mul_ne_zero (show (2:M) ≠ 0 by norm_num) t.nonzero) using 1
      ring
    · have ha : (r i-l)*(u i-e) = 2*h :=
        t.slope ((on_iff h₁ h₃).mp (hp i).1) (hd i) (hx i) (hm i)
      linear_combination ha
  · intro i
    change axis (Point.some (hp i) - Point.some hh) = some (u i)
    rw [sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne (hx i)]
    simp only [axis,slope_of_X_ne (hx i),addX,negY,toAffine,h₁,h₃,
      zero_mul,sub_zero,add_zero,sub_neg_eq_add,u]

end Septic.Cubic
