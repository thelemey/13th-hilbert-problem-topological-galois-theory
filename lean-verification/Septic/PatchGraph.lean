import Septic.LocalEquation

/-! Записка 49, §6. Три тождества для абсциссы u и ординаты z
на отмеченной модели. Здесь x и y отсчитываются от восьмой точки. -/
namespace Septic.Diagram.Patch
open Pointed
variable {M : Type} [Field M] {p : Patch M} {x y u z : M}

def first (p : Patch M) (x y u : M) :=
  x*y*(u+2*p.b*p.h)+4*p.a*p.e*y+4*p.b*(p.a+p.c*x)

def second (p : Patch M) (x y u : M) :=
  x^2*u-4*p.b^2-(4*p.b*p.d-4*p.a*p.e)*x-2*p.b*p.h*x^2-
    4*p.b*(p.e+p.i*x+p.j*x^2)*y

def third (p : Patch M) (x u z : M) :=
  2*p.b*x*z-(p.branch 1*x+4*p.b^2)*u+(p.branch 1)^2-4*p.b^2*p.branch 2-
    2*p.b^2*p.branch 3*x

structure ChartPoint (p : Patch M) (x y u z : M) : Prop where
  x_ne : x ≠ 0
  y_ne : y ≠ 0
  fst : p.first x y u = 0
  snd : p.second x y u = 0
  last : p.third x u z = 0

theorem chart_point (hx : x ≠ 0) (hy : y ≠ 0) (he : p.eqn x y = 0)
    (hv : (p.ord x y)^2 = quarticAt p.branch x)
    (g : Graph p.branch p.b x (p.ord x y) u z) : ChartPoint p x y u z := by
  have hh : p.second x y u = 0 := by
    have hg := g.fst
    simp [ord,branch] at hg
    unfold second
    linear_combination hg
  refine ⟨hx,hy,?_,hh,?_⟩
  · apply mul_left_cancel₀ hx
    unfold first
    unfold second at hh
    unfold eqn at he
    linear_combination y*hh + 4*p.b*he
  · have hr := g.zero (show p.b^2 = p.branch 0 by rfl) hx hv
    have hz := g.snd
    unfold relation at hr
    unfold Pointed.middle at hr hz
    rw [show p.branch 0 = p.b^2 by rfl] at hr hz
    unfold third
    linear_combination hr - x*hz

end Septic.Diagram.Patch
