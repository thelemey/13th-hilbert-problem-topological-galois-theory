import Septic.RankSeptic

/-! Записка 16, §3. Специализируем s=0 до вычисления производных.
Коэффициенты дискриминанта септики заданы явным разложением.
Нулевой результант по модулю 13 для e,q не мешает применить 17. -/
namespace Septic.RankBranch
open Lean.Grind
variable {K : Type} [CommRing K]

def delta (t c : K) :=
  -108*c^4*t^3-864*c^3*t^6-72*c^2*t^2-2592*c*t^5-15552*t^8-12*t

def big (t c : K) :=
  -46656*c^7-373248*c^5*t^6-1333584*c^4*t^2-746496*c^3*t^12-
    7620480*c^2*t^8-7260624*c*t^4-15116544*t^14-823543

theorem cubic (t c x : K) :
    (x^3+t*x)^3-(x^2+3*t)*(x^7+3*t^2*x^3+c*x+1) =
      (-8*t^3-c)*x^3-x^2-3*t*c*x-3*t ∧
    RankSeptic.disc (-8*t^3-c) (-1) (-3*t*c) (-3*t) = delta t c := by
  unfold RankSeptic.disc delta
  grind

def e (c : K) := big 1 c
def Et (c : K) := -2239488*c^5-2667168*c^4-8957952*c^3-60963840*c^2-29042496*c-211631616
def Ec (c : K) := -326592*c^6-1866240*c^4-5334336*c^3-2239488*c^2-15240960*c-7260624
def Dt (c : K) := -324*c^4-5184*c^3-144*c^2-12960*c-124428
def Dc (c : K) := -432*c^3-2592*c^2-144*c-2592
def q (c : K) := Dt c*Ec c - Dc c*Et c

set_option maxHeartbeats 850000 in
theorem derivatives (c u v z : K) (hz : z^2 = 0) :
    big (1+z*u) (c+z*v) = e c + z*(u*Et c+v*Ec c) ∧
    delta (1+z*u) (c+z*v) = delta 1 c + z*(u*Dt c+v*Dc c) := by
  unfold e big delta Et Ec Dt Dc
  grind

theorem horizontal [IsCharP K 13] :
    e (8 : K) = 0 ∧ q (8 : K) = 10 ∧ e (10 : K) = 0 ∧ q (10 : K) = 0 := by
  unfold e big q Dt Dc Et Ec
  grind

theorem simple [IsCharP K 13] (c : K) :
    (-2*c^6-4*c^5-5*c^4+2*c^3+2*c^2-c+6)*Ec c +
      (c^5+2*c^4+3*c^3+4*c^2+3*c+5)*e c = 1 := by
  unfold e big Ec
  grind

theorem coprime [IsCharP K 17] (c : K) :
    (-c^6-3*c^5+3*c^4-7*c^3-8*c^2-2*c+7)*q c +
      (-7*c^9+3*c^8-2*c^7+5*c^6+c^5-3*c^4+4*c^3+2*c^2-4*c+3)*e c = 1 := by
  unfold e big q Dt Dc Et Ec
  grind

end Septic.RankBranch
