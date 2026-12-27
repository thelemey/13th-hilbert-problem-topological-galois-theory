import Septic.CorrectedLimit

/-! Записка 45, §§7–8. На опорной метке j выбираем рациональную
нормировку. Коэффициент в квадрате отличается от единицы на кратное
(p-q)² с целым в точке множителем. -/
namespace Septic
variable {M : Type} [Field M] {p q s j w a y : M}
    {V : ValuationSubring M} {u r J : Resid V}

def chartScale (p q j w : M) := midTerm p q j / (2*w)

def chartError (p q j : M) := (4*((j-p)*(j-q)))⁻¹

theorem chart_scale_square [CharZero M] (hw : w^2 = s*((j-p)*(j-q)))
    (hs : s ≠ 0) (hj : j-p ≠ 0) (hj' : j-q ≠ 0) :
    chartScale p q j w ^ 2 * s = 1 + (p-q)^2 * chartError p q j := by
  rw [chartScale,div_pow,mul_pow,hw,chartError,midTerm]
  field_simp
  ring

theorem chart_adjusted [CharZero M] (hw : w^2 = s*((j-p)*(j-q)))
    (hs : s ≠ 0) (hj : j-p ≠ 0) (hj' : j-q ≠ 0)
    (hy : y^2*(a-q) = s*(a-p)) :
    (chartScale p q j w*y)^2*(a-q) = (1+(p-q)^2 * chartError p q j)*(a-p) := by
  rw [mul_pow,mul_assoc,hy,← mul_assoc,chart_scale_square hw hs hj hj']

theorem reduces_scale [CharZero (Resid V)] (hp : Reduces V p u) (hq : Reduces V q u)
    (hj : Reduces V j J) (hw : Reduces V w (r*(J-u))) (hn : J ≠ u) (hr : r ≠ 0) :
    Reduces V (chartScale p q j w) r⁻¹ := by
  have he := (reduces_midTerm hp hq hj).div ((Reduces.ofNat V 2).mul hw)
    (mul_ne_zero two_ne_zero (mul_ne_zero hr (sub_ne_zero.mpr hn)))
  rw [show 2*(J-u)/(2*(r*(J-u))) = r⁻¹ by field_simp [sub_ne_zero.mpr hn]] at he
  exact he

theorem reduces_chart_error [CharZero (Resid V)] (hp : Reduces V p u) (hq : Reduces V q u)
    (hj : Reduces V j J) (hn : J ≠ u) :
    Reduces V (chartError p q j) (chartError u u J) :=
  ((Reduces.ofNat V 4).mul ((hj.sub hp).mul (hj.sub hq))).inv
    (mul_ne_zero (by norm_num) (mul_ne_zero (sub_ne_zero.mpr hn) (sub_ne_zero.mpr hn)))

end Septic
