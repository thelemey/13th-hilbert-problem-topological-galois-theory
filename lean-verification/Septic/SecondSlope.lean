import Septic.PatchGraph
import Septic.SecondCenter

/-! Записка 49, §6. Вторая проекция на отмеченной модели. При
a=0 она выражается сразу через абсциссу, иначе через наклон прямой
из центра (centerX,centerY). -/
namespace Septic.Diagram.Patch
variable {M : Type} [Field M] {p : Patch M} {x y u z v : M}

theorem ChartPoint.ramified (g : p.ChartPoint x y u z) (ha : p.a = 0) :
    y*(u+2*p.b*p.h) = -4*p.b*p.c := by
  have he := g.fst
  unfold first at he
  rw [ha] at he
  apply mul_left_cancel₀ g.x_ne
  linear_combination he

set_option maxHeartbeats 600000 in
theorem ChartPoint.line [CharZero M] (g : p.ChartPoint x y u z)
    (hb : p.b ≠ 0) (hc : p.c = -p.a*v) :
    (-2*p.a-p.offset v*y)*(u-p.centerX v) = y*(z-p.centerY v) := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (2:M) ≠ 0 by norm_num) hb)
    (pow_ne_zero 2 g.x_ne))
  obtain ⟨_,_,h₁,h₂,h₃⟩ := g
  unfold first at h₁
  unfold second at h₂
  unfold third at h₃
  simp [branch,hc] at h₁ h₃
  simp only [centerY,centerX,offset,
    show p.branch 3 = 2*p.d*p.h-4*(p.a*p.j+p.c*p.i) by rfl,hc]
  linear_combination -4*p.a*p.b*h₂ -
    4*(p.b^2+(p.b^2*v+p.b*p.d-p.a*p.e)*x)*h₁ - x*y*h₃

theorem inverse_pair {x r : Label → M} {a s l : M}
    (hn : a ≠ 0) (h : ∀ i, (x i-s)*(r i+l) = a) : ProjectivePair x r := by
  refine ⟨-l,a+s*l,1,-s,?_,fun i => ?_⟩
  · convert neg_ne_zero.mpr hn using 1
    ring
  · linear_combination h i

end Septic.Diagram.Patch
