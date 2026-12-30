/-! Записка 16, §6. Первая струя при (0,1,0) по модулю 13.
X произволен, поэтому тождества можно применять и в кольце многочленов.
Вместо деления в семимерной алгебре даны полиномиальные сертификаты. -/
namespace Septic.RankSeptic
open Lean.Grind
variable {K : Type} [CommRing K] [IsCharP K 13]

def f (x : K) := x^7+3*x^3+1
def q (x : K) := x^3+x
def H (x : K) := x^2+5*x+4
def J (x : K) := 12*x^3+11*x^2+2*x+6
def fx (x : K) := 7*x^6+9*x^2

def hess (a b c d x : K) :=
  (b^2-3*a*c)*x^2 + (b*c-9*a*d)*x + c^2-3*b*d
def disc (a b c d : K) := b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

set_option maxHeartbeats 950000 in
/-- ds=u, dt=v, dc=w, параметр e имеет квадрат нуль. 1/3=9. -/
theorem jet (x e u v w : K) (he : e^2 = 0) :
    let s := e*u
    let t := 1+e*v
    let c := e*w
    let a := -2*s^4-9*s^2*t+3*t^2
    let b := 5*s^5+19*s^3*t-18*s*t^2
    let F := x^7+a*x^3+b*x^2+c*x+1
    let Q := x^3+s*x^2+t*x-9*s^3-2*s*t
    let P := x^2+3*s*x+3*(t+s^2)
    let A := 5+e*(2*v+12*w)
    let B := 12+e*(9*u)
    let C := e*(10*u+10*w)
    let D := 10+e*(10*v)
    F = f x + e*(8*x^2*u+6*x^3*v+x*w) ∧
    Q = q x + e*((x^2+11)*u+x*v) ∧
    Q^3-P*F = A*x^3+B*x^2+C*x+D ∧
    hess A B C D x = H x + e*((x^2+3*x+3)*u+(7*x+4)*v+(6*x^2+2*x)*w) ∧
    disc A B C D = 10 + e*(8*u+8*v+8*w) := by
  dsimp only [f,q,H,hess,disc]
  grind

theorem jacobian (x : K) : 2*H x*(15*x^2+24*x) -
    3*(5*x^3+12*x^2+10)*(2*x+5) = J x := by
  unfold H J
  grind

theorem inverse (x : K) :
    fx x * J x * q x * (1+7*x+2*x^2+5*x^3+x^4+6*x^5+7*x^6) - 1 =
    f x * (12+5*x^3+6*x^4+10*x^5+6*x^6+7*x^8+10*x^9+3*x^10+3*x^11) := by
  unfold fx J q f
  grind

/-- Числитель после умножения на 3δ. Все три частные производные δ равны 8. -/
def num (x fy Qy Hy : K) :=
  30*(q x * (fx x*Hy-fy*(2*x+5)) - 2*H x*(fx x*Qy-fy*(3*x^2+1))) -
    8*H x*q x*fx x

def row (x a b c d e g h : K) := a+b*x+c*x^2+d*x^3+e*x^4+g*x^5+h*x^6

theorem residues (x : K) :
    num x (8*x^2) (x^2+11) (x^2+3*x+3) - 30*fx x*J x*row x 9 1 5 7 0 7 5 =
      f x * (6*x^2+5*x^3+11*x^4+4*x^5+8*x^6+8*x^7+10*x^8) ∧
    num x (6*x^3) x (7*x+4) - 30*fx x*J x*row x 6 6 4 8 2 0 2 =
      f x * (4*x^2+8*x^3+10*x^4+9*x^6+8*x^7+4*x^8) ∧
    num x x 0 (6*x^2+2*x) - 30*fx x*J x*row x 8 5 2 11 7 5 0 =
      f x * (6*x+8*x^2+11*x^3+7*x^4+4*x^5+8*x^6+10*x^7) := by
  unfold num row fx J q f H
  grind

theorem determinant :
    ((1 : Int)*(4*11-8*2) - 5*(6*11-8*5) + 7*(6*2-4*5)) % 13 = 11 := by decide

end Septic.RankSeptic
