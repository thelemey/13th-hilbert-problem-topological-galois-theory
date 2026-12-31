import Septic.SurfaceExample
import Septic.SurfacePlucker

/-! Записка 23, лемма 3 для системы 15. Условие на открытую
часть и проверка этого условия на семёрке из §6. -/
namespace Septic.SurfaceIsotropic
open Lean.Grind SurfaceRoots
variable {F : Type} [Field F] {x y z : V F}

def centered (y : V F) := tr y (fun t => t) = 0

def Rigid (x : V F) :=
  ∀ y, centered y → iso y (sq y) →
    dot x y = 0 → dot x (sq y) = 0 → dot (sq x) y = 0 →
    ∃ b : F, ∀ i, y i = b*x i

theorem example_rigid (h : TestPoint x) (hc : Constants F) : Rigid x := by
  intro y h₀ hy h₁ hr h₂
  obtain ⟨a,b,c,d,e,f,g,he⟩ := coordinates x h.distinct y
  have ha : tr x (poly a b c d e f g) = 0 := by
    simpa only [centered,tr,he] using h₀
  have hb : tr x (fun t => t*poly a b c d e f g t) = 0 := by
    simpa only [tr,dot,he] using h₁
  have hd : tr x (fun t => t^2*poly a b c d e f g t) = 0 := by
    simpa only [tr,dot,sq,he] using h₂
  have hq : tr x (fun t => (poly a b c d e f g t)^2) = 0 := by
    have hh := hy.1
    simp only [dot,he] at hh
    simp only [tr]
    grind
  have hr' : tr x (fun t => t*(poly a b c d e f g t)^2) = 0 := by
    simpa only [tr,dot,sq,he] using hr
  have hs : tr x (fun t => (poly a b c d e f g t)^3) = 0 := by
    have hh := hy.2.1
    simp only [dot,sq,he] at hh
    simp only [tr]
    grind
  have hp := polynomial_case h hc a b c d e f g ha hb hd hq hr' hs
  exact ⟨b,fun i => (he i).trans (hp (x i))⟩

theorem no_line {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (h₂ : (2:F) ≠ 0)
    (hx : iso x (sq x)) (hy : iso y (sq y)) (hz : iso z (sq z))
    (ix : regular x) (iy : regular y) (hy₀ : centered y) (ht : Rigid x)
    (h : ∀ i j, entry z i j = a*entry x i j + b*entry y i j) :
    ∃ m : F, m ≠ 0 ∧ ∀ i, y i = m*x i := by
  obtain ⟨p,q,r,_⟩ := four_products ha hb h₂ hx hy hz ix iy h
  obtain ⟨m,hm⟩ := ht y hy₀ hy p q r
  refine ⟨m,?_,hm⟩
  intro he
  exact iy.1 (by rw [hm,he]; grind)

theorem example_no_line {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (h₂ : (2:F) ≠ 0)
    (h : TestPoint x) (hc : Constants F)
    (hy : iso y (sq y)) (hz : iso z (sq z)) (iy : regular y) (hy₀ : centered y)
    (he : ∀ i j, entry z i j = a*entry x i j + b*entry y i j) :
    ∃ m : F, m ≠ 0 ∧ ∀ i, y i = m*x i := by
  have hn (i) : x i ≠ 0 := by
    intro hi
    have hh := h.roots i
    rw [hi] at hh
    have h₁ : (1:F) = 0 := by grind
    exact h₂ (by rw [show (2:F) = 1+1 by grind,h₁]; grind)
  have ix : regular x := ⟨hn _,hn _,fun he' =>
    (by decide : (0:Fin 7) ≠ 1) (h.distinct 0 1 he')⟩
  have hx : iso x (sq x) := by
    have h₁ := h.two
    have h₃ := h.three
    have h₄ := h.four
    simp only [tr] at h₁ h₃ h₄
    simp only [iso,dot,sq]
    exact ⟨by grind,by grind,by grind⟩
  exact no_line ha hb h₂ hx hy hz ix iy hy₀ (example_rigid h hc) he

end Septic.SurfaceIsotropic
