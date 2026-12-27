import Septic.EqualSigns

/-! Записка 46, §5. Дополнительная дробно-линейная замена
устраняет сдвиг от рационального выбора масштаба. После умножения
на единицу ошибка в точности равна отклонению из записки 45. -/
namespace Septic
open scoped WithZero
variable {M : Type} [Field M] {p q β j w : M} {t z y : Label → M} {v : Valuation M ℤᵐ⁰}
    {U b r : Resid v.valuationSubring}

def motionChart (p q β : M) (R : Label → M) :=
  fractional (1+(p-q)*β*p) (q+(p-q)/4) ((p-q)*β) 1 ∘ R

theorem motion_error [CharZero M] {a Y R : M} (hw : w ≠ 0)
    (hf : chartFactor p q β a ≠ 0)
    (hr : R = (a-q + chartScale p q j w*Y*(a-q))/(2*chartFactor p q β a))
    (hn : (p-q)*β*R+1 ≠ 0) :
    (fractional (1+(p-q)*β*p) (q+(p-q)/4) ((p-q)*β) 1 R - a) *
      (4*w*((p-q)*β*R+1)) = deviation p q j w a (Y*(a-q)) := by
  have he := (eq_div_iff (mul_ne_zero (two_ne_zero : (2:M) ≠ 0) hf)).mp hr
  rw [chartScale] at he
  field_simp at he
  rw [fractional,sub_mul,div_mul_eq_mul_div,← mul_assoc, mul_div_cancel_right₀ _ hn]
  unfold chartFactor at he
  unfold deviation
  unfold midTerm at he ⊢
  linear_combination he

theorem motion_projective [CharZero (Resid v.valuationSubring)]
    (hp : Reduces v.valuationSubring p U) (hq : Reduces v.valuationSubring q U)
    (hb : Reduces v.valuationSubring β b) (R : Label → M) (hr : ∀ i, v (R i) ≤ 1) :
    ProjectivePair R (motionChart p q β R) ∧ ∀ i, v ((p-q)*β*R i+1) = 1 := by
  let V := v.valuationSubring
  have hd : Reduces V (p-q) 0 := by simpa using hp.sub hq
  have hu : Reduces V ((p-q)*β) 0 := by simpa using hd.mul hb
  have hh (i) : v ((p-q)*β*R i+1) = 1 := by
    obtain ⟨a,ha⟩ := reduce_integral (hr i)
    exact ((hu.mul ha).add (Reduces.one V)).val_eq (by simp)
  have he := (((Reduces.one V).add (hu.mul hp)).mul (Reduces.one V)).sub
    ((hq.add (hd.div (Reduces.ofNat V 4) (by norm_num))).mul hu)
  exact ⟨ProjectivePair.fraction (he.ne_zero (by simp))
    (fun i h => zero_ne_one ((map_zero v).symm.trans (h ▸ hh i))) (fun _ => rfl),hh⟩

end Septic
