import Septic.NinetyParameter
import Mathlib.Data.Real.Sqrt

/-! Записка 52. Вещественное расположение двух экстремумов над общим отрицательным значением. -/
namespace Septic.Ninety
open Real

noncomputable def lambdaReal : ℝ := (3+2*Real.sqrt 21)/9

theorem real_parameter : Parameter lambdaReal ∧ 1 < lambdaReal := by
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)
  refine ⟨choose_parameter he,?_⟩
  have hh := Real.sqrt_nonneg 21
  unfold lambdaReal
  nlinarith

theorem real_critical {l : ℝ} (h : Parameter l) (hl : 1 < l) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ b < l ∧
      q l a = 0 ∧ q l b = 0 ∧ f l a = branch l ∧ f l b = branch l ∧ branch l < 0 := by
  let r := Real.sqrt ((6*l+5)^2-112*l)
  have he : r^2 = (6*l+5)^2-112*l := Real.sq_sqrt (by nlinarith [sq_nonneg (6*l-9)])
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  let a := (6*l+5-r)/14
  let b := (6*l+5+r)/14
  have ha : q l a = 0 := by unfold q a; linear_combination he/28
  have hb : q l b = 0 := by unfold q b; linear_combination he/28
  refine ⟨a,b,?_,?_,?_,?_,ha,hb,h.common ha,h.common hb,?_⟩
  · unfold a
    nlinarith
  · unfold a
    nlinarith [sq_nonneg (r-(6*l-9))]
  · unfold b
    nlinarith [sq_nonneg (r+(6*l-9))]
  · unfold b
    nlinarith [sq_nonneg (l-1)]
  unfold branch
  linarith

theorem real_layout :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ b < lambdaReal ∧
      q lambdaReal a = 0 ∧ q lambdaReal b = 0 ∧ f lambdaReal a = branch lambdaReal ∧
      f lambdaReal b = branch lambdaReal ∧ branch lambdaReal < 0 :=
  real_critical real_parameter.1 real_parameter.2

end Septic.Ninety
