/-! Записка 35, §§4–6. Локальные гессианы на накрытии
и ветвление в семействе над прямой t=0. Все формулы целые. -/
namespace Septic.SepticCentres
open Lean.Grind
variable {K : Type} [CommRing K]

def hessian (a b c : K) := (2*a)*(2*c)-b*b

theorem morse (a b : K) :
    hessian a 0 b = 4*a*b ∧ hessian (-a) (-a) (-a) = 3*a^2 ∧
    hessian a b 0 = -(b^2) := by
  unfold hessian
  constructor
  · grind
  constructor <;> grind

theorem cubic (x y : K) :
    x*y + x*(-x-y) + y*(-x-y) = -x^2-x*y-y^2 ∧
    -(x*y*(-x-y)) = x^2*y+x*y^2 := by
  constructor <;> grind

def f (v x : K) := x^7+v*x^3+1
def df (v x : K) := 7*x^6+3*v*x^2
def ddf (v x : K) := 42*x^5+6*v*x

theorem critical (v x : K) (h : f v x = 0) (hd : df v x = 0) :
    4*x^7 = 3 ∧ 4*v*x^3 = -7 ∧ x^2*ddf v x = 21 := by
  have ha : x*df v x - 3*f v x = 4*x^7-3 := by unfold f df; grind
  have hb : 7*f v x - x*df v x = 4*v*x^3+7 := by unfold f df; grind
  have hc : x^2*ddf v x = 9*x*df v x - 21*f v x+21 := by unfold f df ddf; grind
  rw [h,hd] at ha hb hc
  refine ⟨?_,?_,?_⟩
  · calc
      _ = 4*x^7-3+3 := by grind
      _ = 3 := by rw [← ha]; grind
  · calc
      _ = 4*v*x^3+7-7 := by grind
      _ = -7 := by rw [← hb]; grind
  · rw [hc]
    grind

theorem ordinary (h21 : (21 : K) ≠ 0) {v x : K}
    (h : f v x = 0) (hd : df v x = 0) :
    ddf v x ≠ 0 ∧ 28*x^6 ≠ 0 := by
  obtain ⟨ha,_,hb⟩ := critical v x h hd
  constructor
  · intro hn
    rw [hn,Semiring.mul_zero] at hb
    exact h21 hb.symm
  · intro hn
    have hu : x*(28*x^6) = 7*(4*x^7) := by grind
    rw [hn,ha] at hu
    grind

theorem inverse {v x : K} (h : f v x = 0) (hd : df v x = 0) :
    49*x = 12*v^2 := by
  obtain ⟨ha,hb,_⟩ := critical v x h hd
  have hu : (4*v*x^3)^2*x = 4*v^2*(4*x^7) := by grind
  rw [ha,hb] at hu
  grind

theorem unique (hc : ∀ a b : K, 49*a = 49*b → a = b) {v x y : K}
    (h : f v x = 0) (hd : df v x = 0) (h' : f v y = 0) (hd' : df v y = 0) :
    x = y := hc x y ((inverse h hd).trans (inverse h' hd').symm)

theorem branch {v x : K} (h : f v x = 0) (hd : df v x = 0) :
    6912*v^7+823543 = 0 := by
  obtain ⟨ha,hb,_⟩ := critical v x h hd
  have hu : (4*v*x^3)^7 = 256*v^7*(4*x^7)^3 := by grind
  rw [ha,hb] at hu
  calc
    _ = 256*v^7*3^3+823543 := by grind
    _ = 0 := by rw [← hu]; grind

theorem sizes :
    7*6*5*4*3*2*1 = 2*2520 ∧ 2*(7-1) = 12 ∧ 6/2 = 3 := by decide

end Septic.SepticCentres
