import Septic.SurfaceCubics

/-! Записка 23, §§5–6. Три сертификата Безу для F=t^7+t^2+1.
Формулы Q,R и B из следов взяты с множителями 25, 6125, 175. -/
namespace Septic.SurfaceRoots
open Lean.Grind
variable {K : Type} [CommRing K]

theorem septic (u : K) :
    (43750*u^5+420175*u^4-61250*u^3-588245*u^2+85750*u+836043)*(u^7+u^2+1) +
    (-6250*u^6-60025*u^5+8750*u^4+84035*u^3-12250*u^2-123899*u-42875)*(7*u^6+2*u)
    = 836043 := by grind

theorem mobius (u : K) :
    (219403597437500*u^5+1162899769882550*u^4+17638918508750*u^3-
      3229904394307885*u^2-40179674358250*u-7528911209072565)*SurfaceCubics.num u 1 0 1 +
    (-31343371062500*u^6-166128538554650*u^5-21325868138750*u^4+
      361737790339765*u^3+32437080135250*u^2+1503522528520763*u-28125772050775)*
      (-980*u^6-1470*u^4+20*u) = 105404756927015910 := by
  unfold SurfaceCubics.num
  grind

def quad (a b c x : K) := a*x^2+b*x+c
def res (a b c d e f : K) := (a*f-c*d)^2-(a*e-b*d)*(b*f-c*e)

theorem eliminate (a b c d e f x : K) (h : quad a b c x = 0) (k : quad d e f x = 0) :
    res a b c d e f = 0 := by
  have he : res a b c d e f =
      (a*f-c*d-(a*e-b*d)*x)*(a*quad d e f x - d*quad a b c x) -
      (a*e-b*d)*(b*quad d e f x - e*quad a b c x) := by
    unfold res quad
    grind
  rw [he,h,k]
  grind

def norm (u : K) := 250*u^2-4802*u-350
def c₁ (u : K) := -343*u^2-100*u
def a₂ (u : K) := 180075*u+91875
def b₂ (u : K) := -36750*u^2-308700
def c₂ (u : K) := 3750*u^3+144060*u^2+47250*u+50421
def obstruction (u : K) := res (-125) 490 (c₁ u) (a₂ u) (b₂ u) (c₂ u)

theorem bezout (u : K) :
    (1085885381377321288036875*u^5+706561782390531272531250*u^4+
      322761666949093279687500*u^3-1064151175942395242296875*u^2-
      323480852532798113671875*u+617453476981729996623750)*norm u +
    (1371907108198-71154749750*u)*obstruction u = 56373175082792932565906250 := by
  unfold norm obstruction res c₁ a₂ b₂ c₂
  grind

theorem both_planes (u x : K) (hn : (56373175082792932565906250 : K) ≠ 0)
    (hu : norm u = 0) (hq : quad (-125) 490 (c₁ u) x = 0) :
    quad (a₂ u) (b₂ u) (c₂ u) x ≠ 0 := by
  intro hr
  have he : obstruction u = 0 := eliminate _ _ _ _ _ _ _ hq hr
  have h := bezout u
  rw [hu, he, Semiring.mul_zero, Semiring.mul_zero, Semiring.add_zero] at h
  exact hn h.symm

end Septic.SurfaceRoots
