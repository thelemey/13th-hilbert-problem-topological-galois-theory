/-! Записка 63, §5. Якобиан шести уравнений и три локальных
дискриминанта. Верхний блок задан остатками из (2), нижний левый
блок произволен. Проверка не требует расщепления кубики над F₂₉. -/
namespace Septic.QuarticLift
open Lean.Grind
variable {K : Type} [CommRing K]

def det (a b c d e f g h i : K) := a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)
def A (x : K) := 7+15*x
def B (x : K) := 18+22*x+3*x^2
def C (x : K) := 1+15*x+8*x^2

theorem vandermonde (x y z : K) :
    det (A x) (B x) (C x) (A y) (B y) (C y) (A z) (B z) (C z) =
    (-1198)*(y-x)*(z-x)*(z-y) := by
  unfold det A B C
  grind

theorem residue (h : (29 : K) = 0) : (-1198 : K) = 20 ∧ (16 : K)*20 = 1 := by
  constructor
  · calc
      _ = 20-42*(29 : K) := by grind
      _ = _ := by rw [h]; grind
  · calc
      _ = 1+11*(29 : K) := by grind
      _ = _ := by rw [h]; grind

def Regular (a : K) := ∀ u : K, a*u = 0 → u = 0

theorem regular_mul {a b : K} (ha : Regular a) (hb : Regular b) : Regular (a*b) := by
  intro u hu
  exact hb _ (ha _ (by rw [← Semiring.mul_assoc]; exact hu))

theorem cancel (h : (29 : K) = 0) : Regular (-1198 : K) := by
  intro u hu
  obtain ⟨hl,hr⟩ := residue h
  rw [hl] at hu
  calc
    u = (16*20)*u := by rw [hr]; grind
    _ = 0 := by rw [Semiring.mul_assoc,hu]; grind

def dot (a b c r s t : K) := a*r+b*s+c*t

theorem cramer (a b c d e f g h i r s t : K)
    (hu : dot a b c r s t = 0) (hv : dot d e f r s t = 0)
    (hw : dot g h i r s t = 0) (hn : Regular (det a b c d e f g h i)) :
    r = 0 ∧ s = 0 ∧ t = 0 := by
  have he (l m n : K) :
      l*dot a b c r s t + m*dot d e f r s t + n*dot g h i r s t = 0 := by
    rw [hu,hv,hw]
    grind
  refine ⟨hn _ ?_,hn _ ?_,hn _ ?_⟩
  · apply Eq.trans _ (he (e*i-f*h) (c*h-b*i) (b*f-c*e))
    unfold det dot
    grind
  · apply Eq.trans _ (he (f*g-d*i) (a*i-c*g) (c*d-a*f))
    unfold det dot
    grind
  · apply Eq.trans _ (he (d*h-e*g) (b*g-a*h) (a*e-b*d))
    unfold det dot
    grind

theorem jacobian (x y z : K) (h : (29 : K) = 0)
    (hxy : Regular (y-x)) (hxz : Regular (z-x)) (hyz : Regular (z-y))
    (p q w : K) (hp : Regular p) (hq : Regular q) (hw : Regular w)
    (a b c d e f g j i : K) (r s t u v l : K)
    (hx : dot (A x) (B x) (C x) r s t = 0)
    (hy : dot (A y) (B y) (C y) r s t = 0)
    (hz : dot (A z) (B z) (C z) r s t = 0)
    (hu : dot a b c r s t + p*u = 0) (hv : dot d e f r s t + q*v = 0)
    (hl : dot g j i r s t + w*l = 0) :
    r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0 ∧ v = 0 ∧ l = 0 := by
  obtain ⟨rfl,rfl,rfl⟩ := cramer _ _ _ _ _ _ _ _ _ _ _ _ hx hy hz
    (by rw [vandermonde]; exact regular_mul (regular_mul (regular_mul (cancel h) hxy) hxz) hyz)
  have zero (x : K) : 0+x = x := by grind
  simp only [dot,Semiring.mul_zero,zero] at hu hv hl
  exact ⟨rfl,rfl,rfl,hp _ hu,hq _ hv,hw _ hl⟩

def disc (b c : K) := b^2-4*c

theorem disc_expansion (x b c : K) :
    disc (-2*x+b) (x^2+c) = -4*(x^2+(-2*x+b)*x+(x^2+c))+b^2 := by
  unfold disc
  grind

theorem differential (x b c R : K) (hb : b^2 = 0) :
    R * disc (-2*x+b) (x^2+c) = -4*((x^2+(-2*x+b)*x+(x^2+c))*R) := by
  rw [disc_expansion,hb]
  grind

end Septic.QuarticLift
