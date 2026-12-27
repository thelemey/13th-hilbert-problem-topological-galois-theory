import Septic.Jacobian

/-! Записка 15, §§2 и 6. Алгебраические тождества и точка на фиксированной
кривой. Сепарабельность и степени расширений сюда не входят. -/

namespace Septic.Cubic

variable {F : Type} [Field F] [CharZero F]

def a (s t : F) := -2*s^4 - 9*s^2*t + 3*t^2
def b (s t : F) := 5*s^5 + 19*s^3*t - 18*s*t^2
def Q (s t x : F) := x^3 + s*x^2 + t*x - s^3/3 - 2*s*t
def P (s t x : F) := x^2 + 3*s*x + 3*(t+s^2)

def A (s t c : F) := -c - 26*s^6/3 - 22*s^4*t + 72*s^2*t^2 - 8*t^3
def B (s t c : F) := -3*c*s - 44*s^7/3 - 68*s^5*t + 8*s^3*t^2 + 48*s*t^3 - 1
def C (s t c : F) := -3*c*s^2 - 3*c*t + s^6*t/3 + 4*s^4*t^2 + 12*s^2*t^3 - 3*s
def D (s t : F) := -s^9/27 - 2*s^7*t/3 - 4*s^5*t^2 - 8*s^3*t^3 - 3*s^2 - 3*t

variable (u v w z x : F)
def R := u*x^3 + v*x^2 + w*x + z
def disc := v^2*w^2 - 4*u*w^3 - 4*v^3*z - 27*u^2*z^2 + 18*u*v*w*z
def H := (v^2-3*u*w)*x^2 + (v*w-9*u*z)*x + w^2-3*v*z
def J := 2*H u v w z x*(3*u*x^2 + 2*v*x + w) -
  3*R u v w z x*(2*(v^2-3*u*w)*x + (v*w-9*u*z))

theorem remainder (s t c : F) :
    Q s t x ^ 3 - P s t x * f (a s t) (b s t) c x =
      R (A s t c) (B s t c) (C s t c) (D s t) x := by
  unfold Q P f a b R A B C D
  ring

omit [CharZero F] in
theorem covariant :
    J u v w z x ^ 2 = 4*H u v w z x ^ 3 - 27*disc u v w z*R u v w z x ^ 2 := by
  unfold J H R disc
  ring

theorem point (s t c θ : F)
    (hx : f (a s t) (b s t) c x = 0)
    (hq : Q s t x ≠ 0) (hθ : θ ≠ 0)
    (hd : θ ^ 6 = disc (A s t c) (B s t c) (C s t c) (D s t)) :
    let X := H (A s t c) (B s t c) (C s t c) (D s t) x / (θ^2 * Q s t x ^ 2)
    let Y := J (A s t c) (B s t c) (C s t c) (D s t) x / (θ^3 * Q s t x ^ 3)
    Y^2 = 4*X^3 - 27 := by
  have hr := remainder x s t c
  rw [hx, mul_zero, sub_zero] at hr
  intro X Y
  unfold X Y
  rw [div_pow, covariant, ← hd, ← hr]
  field_simp

end Septic.Cubic
