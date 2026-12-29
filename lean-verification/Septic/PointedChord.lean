import Septic.MarkedMu

/-! Записка 49, §§6–7. Хорда над двумя листами проекции x.
Третья точка пересечения хорды с кубикой есть −Qₓ. -/
namespace Septic.Diagram.Pointed
variable {M : Type} [Field M] [CharZero M] {Q : Quartic M} {q x v u z w t : M}

def chord (Q : Quartic M) (q x : M) := (Q 1*x+4*Q 0)/(2*q*x)

theorem chord_mul (Q : Quartic M) (hn : q ≠ 0) (hx : x ≠ 0) :
    2*q*x*chord Q q x = Q 1*x+4*Q 0 :=
  mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) hn) hx)

theorem mate_mul (h : Q 0 ≠ 0) :
    4*Q 0*(mateX Q + Q 2) = Q 1^2 := by
  rw [mateX,sub_add_cancel,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h)]

theorem Graph.chord_sum (g : Graph Q q x v u z) (g' : Graph Q q x (-v) w t)
    (hq : q^2 = Q 0) (hn : q ≠ 0) (hx : x ≠ 0) :
    chord Q q x ^ 2 - Q 2 - u - w = mateX Q := by
  have he : Q 0 ≠ 0 := hq ▸ pow_ne_zero 2 hn
  have hh : 4*Q 0*x^2*chord Q q x^2 = (Q 1*x+4*Q 0)^2 := by
    rw [← chord_mul Q hn hx,← hq]
    ring
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (4:M) ≠ 0 by norm_num) he)
    (pow_ne_zero 2 hx))
  linear_combination hh - x^2 * mate_mul he - 4*Q 0 * (g.fst + g'.fst)

theorem Graph.chord_line (g : Graph Q q x v u z) (hq : q^2 = Q 0) (hn : q ≠ 0)
    (hx : x ≠ 0) (hv : v^2 = quarticAt Q x) :
    chord Q q x * (mateX Q-u) + z = -mateY Q q := by
  have h₀ : Q 0 ≠ 0 := hq ▸ pow_ne_zero 2 hn
  have h₂ : (2:M)*q ≠ 0 := mul_ne_zero (by norm_num) hn
  have hh : 2*q*mateY Q q = -middle Q (mateX Q) := mul_div_cancel₀ _ h₂
  have he := g.zero hq hx hv
  have hs := g.snd
  unfold relation at he
  unfold middle at hh he hs
  apply mul_left_cancel₀ (mul_ne_zero h₂ hx)
  linear_combination (mateX Q-u)*chord_mul Q hn hx + he - x*hs + x*hh + mate_mul h₀

theorem Graph.chord_tangent (g : Graph Q q x 0 u z) (hq : q^2 = Q 0) (hn : q ≠ 0)
    (hx : x ≠ 0) (hv : (0:M)^2 = quarticAt Q x) :
    chord Q q x * (2*z) = 3*u^2+2*(pointed Q).a₂*u+(pointed Q).a₄ := by
  have hm : 2*q*chord Q q x = 2*u*x-Q 1 := by
    apply mul_right_cancel₀ hx
    linear_combination chord_mul Q hn hx - 2*g.fst
  have he := g.zero hq hx hv
  have hs := g.snd
  have h₀ : Q 0 ≠ 0 := hq ▸ pow_ne_zero 2 hn
  have hh : 2*Q 0*(chord Q q x*(2*z)) = (2*u*x-Q 1)*(lead Q u*x-middle Q u) := by
    rw [hs,← hm,← hq]
    ring
  apply mul_left_cancel₀ (mul_ne_zero (show (2:M) ≠ 0 by norm_num) h₀)
  rw [hh]
  simp only [pointed]
  unfold relation lead middle at he
  unfold lead middle
  linear_combination u*he + (u^2-4*Q 4*Q 0)*g.fst

end Septic.Diagram.Pointed
