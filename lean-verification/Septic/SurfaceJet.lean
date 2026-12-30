import Septic.SurfaceMobius

/-! Записка 23, §7. Струя произведения линейных множителей до
третьей производной. При неаффинной замене центральные моменты
дают общий корень 6(F')²-7FF'' и его производной. -/
namespace Septic.SurfaceCubics
open Lean.Grind
variable {F : Type} [Field F]

structure Jet (F : Type) where
  val : F
  d : F
  e : F
  f : F

/-- Умножение на линейный множитель с производной один. -/
def addRoot (a : F) (J : Jet F) : Jet F :=
  ⟨a*J.val,J.val+a*J.d,2*J.d+a*J.e,3*J.e+a*J.f⟩

def jets (x : Seven → F) (r : F) : List Seven → Jet F
  | [] => ⟨1,0,0,0⟩
  | i::s => addRoot (r-x i) (jets x r s)

def moment (z : Seven → F) (n : Nat) : List Seven → F
  | [] => 0
  | i::s => (z i)^n+moment z n s

def identities (J : Jet F) (w p q t : F) :=
  w*J.d = p*J.val ∧ w^2*J.e = (p^2-q)*J.val ∧
  w^3*J.f = (p^3-3*p*q+2*t)*J.val

theorem prepend {J : Jet F} {w p q t a z : F}
    (h : identities J w p q t) (ha : a*z = w) :
    identities (addRoot a J) w (z^1+p) (z^2+q) (z^3+t) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  simp only [identities,addRoot]
  refine ⟨?_,?_,?_⟩
  · calc
      _ = a*(z*J.val+w*J.d) := by clear h₁ h₂ h₃; rw [← ha]; grind
      _ = _ := by rw [h₁]; grind
  · calc
      _ = a*(2*z*(w*J.d)+w^2*J.e) := by clear h₁ h₂ h₃; rw [← ha]; grind
      _ = _ := by rw [h₁,h₂]; clear ha h₁ h₂ h₃; grind
  · calc
      _ = a*(3*z*(w^2*J.e)+w^3*J.f) := by clear h₁ h₂ h₃; rw [← ha]; grind
      _ = _ := by rw [h₂,h₃]; clear ha h₁ h₂ h₃; grind

theorem products {x z : Seven → F} {r w : F} (h : ∀ i, (r-x i)*z i = w)
    (s : List Seven) :
    identities (jets x r s) w (moment z 1 s) (moment z 2 s) (moment z 3 s) := by
  induction s with
  | nil =>
    simp only [identities,jets,moment]
    exact ⟨by grind,by grind,by grind⟩
  | cons i s ih => exact prepend ih (h i)

def labels : List Seven := [0,1,2,3,4,5,6]

theorem translated {y : Seven → F} (hy : Centered y) (s : F) :
    moment (fun i => y i-s) 1 labels = -7*s ∧
    moment (fun i => y i-s) 2 labels = 7*s^2 ∧
    moment (fun i => y i-s) 3 labels = -7*s^3 := by
  obtain ⟨h₁,h₂,h₃⟩ := hy 0 1 2 3 4 5 6 (by decide)
  simp only [labels,moment]
  refine ⟨?_,?_,?_⟩
  · clear h₂ h₃
    grind
  · clear h₃
    grind
  · grind

def numerator (J : Jet F) := 6*J.d^2-7*J.val*J.e
def derivative (J : Jet F) := 5*J.d*J.e-7*J.val*J.f

theorem multiple {J : Jet F} {w s : F} (hw : w ≠ 0)
    (h : identities J w (-7*s) (7*s^2) (-7*s^3)) :
    numerator J = 0 ∧ derivative J = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hn : w^2 ≠ 0 := by rw [show w^2 = w*w by grind]; exact nz hw hw
  have hm : w^3 ≠ 0 := by rw [show w^3 = w^2*w by grind]; exact nz hn hw
  constructor
  · apply cancel hn
    unfold numerator
    calc
      _ = 6*(w*J.d)^2-7*J.val*(w^2*J.e) := by clear h₁ h₂ h₃; grind
      _ = _ := by rw [h₁,h₂]; clear h₁ h₂ h₃; grind
  · apply cancel hm
    unfold derivative
    calc
      _ = 5*(w*J.d)*(w^2*J.e)-7*J.val*(w^3*J.f) := by clear h₁ h₂ h₃; grind
      _ = _ := by rw [h₁,h₂,h₃]; clear h₁ h₂ h₃; grind

theorem common_root {x y : Seven → F} (hy : Centered y) {r s w : F}
    (hw : w ≠ 0) (h : ∀ i, (r-x i)*(y i-s) = w) :
    numerator (jets x r labels) = 0 ∧ derivative (jets x r labels) = 0 := by
  have he := products (x := x) (z := fun i => y i-s) h labels
  obtain ⟨ha,hb,hc⟩ := translated hy s
  rw [ha,hb,hc] at he
  exact multiple hw he

end Septic.SurfaceCubics
