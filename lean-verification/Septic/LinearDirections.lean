/-! Записка 29, §§3–5. Направления в трёхмерном
пространстве коэффициентов и замена пары с сохранением f(r). -/
namespace Septic.LinearDirections
open Lean.Grind
variable {K : Type} [CommRing K]

abbrev Row (K : Type) := K × K × K
def det (x y z : Row K) :=
  x.1*(y.2.1*z.2.2-y.2.2*z.2.1) - x.2.1*(y.1*z.2.2-y.2.2*z.1)
    + x.2.2*(y.1*z.2.1-y.2.1*z.1)
def ev (r : K) : Row K := (r^3,r^2,r)
def first (r : K) : Row K := (3*r^2,2*r,1)
def second (r : K) : Row K := (3*r,1,0)

def Q (a b c x : K) := a*x^3+b*x^2+c*x
def D (a b c x : K) := 3*a*x^2+2*b*x+c
def f (a b c x : K) := x^7+Q a b c x+1

theorem jets (a b c r t : K) :
    Q a b c (r+t) = Q a b c r + t*D a b c r + t^2*(3*a*r+b) + t^3*a := by
  unfold Q D
  grind

/-- Все разбиения трёх условий обращения в нуль на струи. -/
theorem minors (r s t : K) :
    det (ev r) (first r) (second r) = -r^3 ∧
    det (ev r) (first r) (ev t) = -r^2*t*(t-r)^2 ∧
    det (ev r) (ev s) (ev t) = r*s*t*(r-s)*(r-t)*(s-t) := by
  simp only [det,ev,first,second]
  exact ⟨by grind,by grind,by grind⟩

theorem smaller (r t : K) :
    r^2*1 - r*(2*r) = -r^2 ∧ r^2*t-r*t^2 = r*t*(r-t) := by
  constructor <;> grind

/-- Координаты (f(r),a,b) при ri=1. -/
def last (r i u a b : K) := i*(u-r^7-a*r^3-b*r^2-1)

theorem coordinates {r i : K} (hi : r*i = 1) (a b c u : K) :
    f a b (last r i u a b) r = u ∧ last r i (f a b c r) a b = c := by
  unfold last f Q
  constructor <;> grind

theorem pencil {r i : K} (hi : r*i = 1) (u a b x : K) :
    f a b (last r i u a b) x =
      f a 0 (last r i u a 0) x + b*x*(x-r) := by
  unfold f Q last
  grind

section
variable {F : Type} [Field F]

theorem repeated {a b c r : F} (hr : r ≠ 0)
    (hq : Q a b c r = 0) (hd : D a b c r = 0) :
    b = -2*a*r ∧ c = a*r^2 ∧ ∀ x, Q a b c x = a*x*(x-r)^2 := by
  unfold Q at hq
  unfold D at hd
  have he : a*r^2+b*r+c = 0 :=
    (Field.of_mul_eq_zero (show r*(a*r^2+b*r+c) = 0 by grind)).resolve_left hr
  have hu : r*(2*a*r+b) = 0 := by
    calc
      _ = (3*a*r^2+2*b*r+c) - (a*r^2+b*r+c) := by clear hq hd he hr; grind
      _ = 0 := by rw [hd,he]; grind
  have hb := (Field.of_mul_eq_zero hu).resolve_left hr
  clear hq hd hr hu
  have h1 : b = -2*a*r := by clear he; grind
  have h2 : c = a*r^2 := by
    calc
      _ = a*r^2 + (a*r^2+b*r+c) - r*(2*a*r+b) := by clear he hb h1; grind
      _ = _ := by rw [hb,he]; grind
  refine ⟨h1,h2,?_⟩
  intro x
  unfold Q
  rw [h1,h2]
  clear he hb h1 h2
  grind

theorem unique {a b c r : F} (hr : r ≠ 0)
    (hq : Q a b c r = 0) (hd : D a b c r = 0)
    (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) {s : F} (hs : s ≠ 0)
    (hz : Q a b c s = 0) : s = r := by
  obtain ⟨hb,hc,h⟩ := repeated hr hq hd
  have ha : a ≠ 0 := by
    intro he
    exact hn ⟨he,by grind,by grind⟩
  rw [h] at hz
  have hf : a*s ≠ 0 := fun he => hs ((Field.of_mul_eq_zero he).resolve_left ha)
  have he := (Field.of_mul_eq_zero hz).resolve_left hf
  have hd' : (s-r)*(s-r) = 0 := by grind
  have e := (Field.of_mul_eq_zero hd').elim id id
  grind

theorem replacement {r s : F} (hs : s ≠ 0)
    (hq : Q 0 1 (-r) s = 0) : D 0 1 (-r) s ≠ 0 := by
  unfold Q at hq
  have he := (Field.of_mul_eq_zero (show s*(s-r) = 0 by grind)).resolve_left hs
  unfold D
  intro hz
  apply hs
  grind

end
end Septic.LinearDirections
