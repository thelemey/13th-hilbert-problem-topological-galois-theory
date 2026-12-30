import Septic.SevenCharacters

/-! Записка 23, §§2–3 и 7. Проверка таблиц и тождеств с целыми
коэффициентами после очистки знаменателей. -/
namespace Septic.SurfaceCubics
open SevenCharacters

def cycles : List (List Nat) :=
  [[1,1,1,1,1,1,1],[2,2,1,1,1],[3,1,1,1,1],[3,3,1],
   [4,2,1],[5,1,1],[3,2,2],[7],[7]]

def chi (k : Nat) (cs : List Nat) : Int :=
  Int.ofNat ((cs.filter fun i => k % i == 0).sum) - 1

def sixTimes (cs : List Nat) : Int :=
  let t := chi 1 cs
  t^3+3*t*chi 2 cs+2*chi 3 cs-6*(t+1)

def sums : List Nat → List Nat
  | [] => [0]
  | a::cs => let s := sums cs
             s ++ (s.map (a + ·))

def subsetRow (n : Nat) := cycles.map fun cs => Int.ofNat ((sums cs).count n)

def canonical : List Int := [49,5,7,1,-1,-1,-1,0,0]

theorem characters :
    cycles.map List.sum = List.replicate 9 7 ∧
    dbl (cycles.map (chi 1)) = table[1]! ∧
    cycles.map sixTimes = canonical.map (6 * ·) ∧
    dbl canonical = decompose [0,1,0,0,1,1,1,0,0] ∧
    dbl (subsetRow 2) = decompose [1,1,0,0,1,0,0,0,0] ∧
    dbl (subsetRow 3) = decompose [1,1,0,0,1,1,0,0,0] ∧
    (subsetRow 3)[0]! - (subsetRow 2)[0]! = 14 := by
  decide +kernel

open Lean.Grind
variable {K : Type} [CommRing K]

def fivePair (x y : K) := 5*x*y*(x+y)+2*(x^3+y^3)

theorem difference (x y z w : K) :
    fivePair x z - fivePair x w - fivePair y z + fivePair y w =
    5*(x-y)*(z-w)*(x+y+z+w) := by
  unfold fivePair
  grind

/-- Все моменты второго и третьего порядка домножены на 7 и 49. -/
def variance (r h : K) := 7*(2*r*h+h^2)-h^2
def third (r h : K) :=
  49*(3*r^2*h+3*r*h^2+h^3)-21*h*(2*r*h+h^2)+2*h^3

theorem six_equal (r h : K) (he : 3*h = -7*r) :
    variance r h = 0 ∧ 9*third r h = -49*28*r^3 := by
  unfold variance third
  constructor <;> grind

def num (t a b c : K) :=
  6*(7*t^6+2*a*t+b)^2-7*(t^7+a*t^2+b*t+c)*(42*t^5+2*a)

theorem degree (t a b c : K) :
    num t a b c = -140*a*t^7-210*b*t^6-294*c*t^5+10*a^2*t^2+10*a*b*t+6*b^2-14*a*c := by
  unfold num
  grind

end Septic.SurfaceCubics
