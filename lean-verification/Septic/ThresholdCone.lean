/-! Записка 21, §§6–9. Локальные тождества и критерий
отсутствия общих корней секстики и производной. -/
namespace Septic.ThresholdCone
open Lean.Grind
variable {K : Type} [CommRing K]

def disc (a b c d : K) : K :=
  b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

def small (s c d : K) := disc (-8) (48*s) (12*s^2-3*c) (-8*s^3-3*d)

theorem at_zero (c : K) :
    disc 3 (-18) c 0 = -12*c^2*(c-27) ∧
    small 1 c 0 = -864*(c^3-36*c^2+432*c-5184) := by
  unfold small disc
  constructor <;> grind

theorem factor (c : K) (h : (43 : K) = 0) :
    c^3-36*c^2+432*c-5184 = (c-9)*(c+6)*(c+10) := by
  grind

theorem no_overlap :
    ([9,37,33] : List Nat).Nodup ∧
    ([9,37,33].all fun c : Nat => c < 43 && c != 0 && c != 27) = true ∧
    864%43 ≠ 0 ∧ 140%43 ≠ 0 ∧ 14%43 ≠ 0 := by decide +kernel

theorem shifted (s c d y : K) :
    let Y := y+2*s
    3*Y^3-18*s*Y^2+c*Y+d = 3*y^3+(c-36*s^2)*y+(d+2*s*c-48*s^3) := by
  grind

theorem second (q h k : K) :
    3*q^3*(6*q*h^2+3*q^2*k)-2*(3*q^2*h)^2 = 9*q^5*k := by grind

def sextic (u : K) := u^6-3*u^5+60*u^4-115*u^3+60*u^2-3*u+1
def slope (u : K) := 6*u^5-15*u^4+240*u^3-345*u^2+120*u-3

/-- 27 R₀ при v=1, w=0. -/
theorem cone (u : K) :
    disc (-216) (216*(1+u)) (9*(1+u)^2-243*u) (-(1+u)^3) =
      51018336 * sextic u := by
  unfold disc sextic
  grind

def exceptional (u v w : K) :=
  let t := u+v+w
  disc (-216) (216*t) (9*t^2-243*(u*v+u*w+v*w)) (-t^3+243*u*v*w)

set_option maxHeartbeats 1500000 in
theorem translation (u v w : K) :
    exceptional (u+w) (v+w) w = exceptional u v 0 := by
  unfold exceptional disc
  grind

theorem chart (u : K) : exceptional u 1 0 = 51018336 * sextic u := by
  rw [← cone]
  unfold exceptional disc
  grind

theorem bezout (u : K) :
    (1200*u^4-2400*u^3+47160*u^2-45960*u+14871)*sextic u +
    (-200*u^5+500*u^4-11810*u^3+17215*u^2-6871*u+583)*slope u = 13122 := by
  unfold sextic slope
  grind

theorem simple (u : K) (hn : (13122 : K) ≠ 0) (hu : sextic u = 0) : slope u ≠ 0 := by
  intro h
  have H := bezout u
  rw [hu,h, Semiring.mul_zero, Semiring.mul_zero, Semiring.add_zero] at H
  exact hn H.symm

theorem threshold (b a d : Nat) (hd : 0 < d) :
    a < (b+3)*d ↔ a/d-2 ≤ b := by
  rw [← Nat.div_lt_iff_lt_mul hd]
  omega

end Septic.ThresholdCone
