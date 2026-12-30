/-! Записка 36, §§4–5. Три масштаба для критических точек
по a и четвёртый для концов упорядоченного слоя. Уравнения
после масштабирования записаны без деления. -/
namespace Septic.TubeScales
open Lean.Grind
variable {K : Type} [CommRing K]

def f (a b c x : K) := x^7+a*x^3+b*x^2+c*x+1
def df (a b c x : K) := 7*x^6+3*a*x^2+2*b*x+c
def crit (b c x : K) := 4*x^7-b*x^2-2*c*x-3

theorem eliminate (a b c x : K) :
    x*df a b c x-3*f a b c x = crit b c x := by unfold f df crit; grind

theorem small (a b c z r : K) :
    let u := z*b
    f a b c (z*r) = z^7*r^7+(z^3*a)*r^3+z*u*r^2+(z*c)*r+1 ∧
    crit b c (z*r) = 4*z^7*r^7-z*u*r^2-2*(z*c)*r-3 := by
  unfold f crit
  constructor <;> grind

theorem middle (a b c z x : K) :
    z*f a b c x = z*x^7+(z*a)*x^3+(z*b)*x^2+(z*c)*x+z ∧
    z*crit b c x = 4*z*x^7-(z*b)*x^2-2*(z*c)*x-3*z := by
  unfold f crit
  constructor <;> grind

theorem large (a b c w x : K) :
    let r := w*x
    w^7*f a b c x = r^7+(w^4*a)*r^3+(w^5*b)*r^2+w*(w^5*c)*r+w^7 ∧
    w^7*crit b c x = 4*r^7-(w^5*b)*r^2-2*w*(w^5*c)*r-3*w^7 := by
  unfold f crit
  constructor <;> grind

theorem small_limit (A r : K) (hr : 2*r = -3) (ha : A*r^3+r+1 = 0) :
    27*A = -4 := by
  have he : A*(2*r)^3 + 4*(2*r) + 8 = 8*(A*r^3+r+1) := by grind
  rw [ha,hr] at he
  grind

theorem middle_limit (A u r : K) (hr : u*r = -2) (ha : A*r^2+u*r+1 = 0) :
    4*A = u^2 := by
  have he : A*(u*r)^2 + u^2*(u*r+1) = u^2*(A*r^2+u*r+1) := by grind
  rw [ha,hr] at he
  grind

theorem large_limit (A u r : K) (hr : 4*r^5 = u) (ha : r^5+A*r+u = 0) :
    A*r = (-5*r^4)*r ∧ 4*A*r = -5*u := by
  rw [← hr] at ha
  rw [← hr]
  constructor <;> grind

theorem separate (A u r s : K) (hr : 4*r^5 = u) (hs : 4*s^5 = u)
    (ha : r^5+A*r+u = 0) (hb : s^5+A*s+u = 0)
    (hc : ∀ i j : K, 4*A*i = 4*A*j → i = j) : r = s :=
  hc r s ((large_limit A u r hr ha).2.trans (large_limit A u s hs hb).2.symm)

theorem infinity (a b c w x : K) :
    let y := w*x
    w^7*f a b c x = y^3*(y^4+w^4*a)+w*(w^4*b)*y^2+w^2*(w^4*c)*y+w^7 := by
  unfold f
  grind

theorem simple_limits (A u x : K) :
    (2*A*x+u)^2-4*A*(A*x^2+u*x+1) = u^2-4*A ∧
    x*(4*x^3)-4*(x^4+A) = -4*A ∧
    x*(20*x^4)-5*(4*x^5-u) = 5*u := by
  constructor
  · grind
  constructor <;> grind

end Septic.TubeScales
