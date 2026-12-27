import Septic.ProjectorCriterion
import Mathlib.Tactic.FieldSimp

/-! Записка 41, §§5, 9. Двойные отношения в однородных
координатах. Инвариантность работает и при переменных коэффициентах. -/
namespace Septic
variable {M : Type} [Field M] {y : Label → M}

def cross (y : Label → M) (i a b c : Label) :=
  ((y i - y a) * (y b - y c)) / ((y i - y c) * (y b - y a))

def bracket (p q : Label → M) (i j : Label) := p i * q j - q i * p j

def crossHom (p q : Label → M) (i a b c : Label) :=
  (bracket p q i a * bracket p q b c) / (bracket p q i c * bracket p q b a)

theorem cross_of_bracket {p q w : Label → M} {d : M}
    (hw : ∀ i, w i ≠ 0) (hd : d ≠ 0)
    (he : ∀ i j, w i * w j * bracket p q i j = d * (y i - y j))
    (i a b c : Label) : crossHom p q i a b c = cross y i a b c := by
  have hn : w i * w a * (w b * w c) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (hw i) (hw a)) (mul_ne_zero (hw b) (hw c))
  unfold crossHom cross
  rw [← mul_div_mul_left _ _ hn,← mul_div_mul_left ((y i - y a) * (y b - y c)) _
    (mul_ne_zero hd hd)]
  congr 1
  · rw [mul_mul_mul_comm (w i * w a),he,he,mul_mul_mul_comm d]
  · rw [show w i * w a * (w b * w c) = w i * w c * (w b * w a) by ring,
      mul_mul_mul_comm (w i * w c),he,he,mul_mul_mul_comm d]

def fractional (A B C D x : M) := (A*x + B) / (C*x + D)

theorem fractional_difference {A B C D x z : M} (hx : C*x + D ≠ 0) (hz : C*z + D ≠ 0) :
    (C*x + D) * (C*z + D) * (fractional A B C D x - fractional A B C D z) =
      (A*D-B*C) * (x-z) := by
  unfold fractional
  field_simp
  ring

theorem cross_fractional {A B C D : M} (hd : A*D-B*C ≠ 0) (hw : ∀ j, C*y j+D ≠ 0)
    (i a b c : Label) :
    cross (fractional A B C D ∘ y) i a b c = cross y i a b c := by
  have h := cross_of_bracket (p := fractional A B C D ∘ y) (q := fun _ => 1)
    (y := y) hw hd (by
      intro r s
      simp only [bracket,Function.comp_apply,mul_one,one_mul]
      exact fractional_difference (hw r) (hw s)) i a b c
  simpa only [crossHom,bracket,mul_one,one_mul,cross] using h

theorem cross_square (y : Label → M) (i a b c : Label) :
    cross (fun j => y j ^ 2) i a b c = cross y i a b c *
      ((y i + y a) * (y b + y c) / ((y i + y c) * (y b + y a))) := by
  unfold cross
  rw [div_mul_div_comm]
  congr 1 <;> ring

end Septic
