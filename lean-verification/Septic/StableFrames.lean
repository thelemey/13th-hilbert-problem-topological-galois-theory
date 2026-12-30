/-! Записка 18, лемма 4. Для фиксированного массива λ
выбираем репер без вырождения второго ковектора. -/
namespace Septic.StableFrames
open Lean.Grind
variable {K V : Type} [CommRing K]

abbrev Vec (K : Type) := K × K × K

def wedge (u v : Vec K) : Vec K :=
  (u.1*v.2.1-u.2.1*v.1,u.1*v.2.2-u.2.2*v.1,u.2.1*v.2.2-u.2.2*v.2.1)

def det (x y z : Vec K) : K :=
  (wedge x y).1*z.2.2 - (wedge x y).2.1*z.2.1 + (wedge x y).2.2*z.1

def mix (A B : V → Vec K) (u v : Vec K) (x : V) : Vec K :=
  let a := wedge (A x) u
  let b := wedge (B x) v
  (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)

def test (A B : V → Vec K) (u v : Vec K) (x y : V) : K :=
  (wedge (mix A B u v x) (mix A B u v y)).1

theorem flip (A B : V → Vec K) (u v : Vec K) (x y : V) :
    test B A v u x y = test A B u v x y := by
  unfold test mix
  simp only [wedge]
  grind

/-- После выбора сюръективного столбца второе слагаемое
может быть произвольным. Хватает одного из двух реперов. -/
theorem first (h2 : (-1 : K) ≠ 1) (A B : V → Vec K)
    (ha : ∀ a, ∃ x, A x = a) :
    ∃ (w u v : Vec K) (x y : V), det w u v ≠ 0 ∧ test A B u v x y ≠ 0 := by
  obtain ⟨x,hx⟩ := ha (0,1,0)
  obtain ⟨y,hy⟩ := ha (0,0,1)
  have he (t : K) : test A B (t,0,0) (0,1,0) x y = t*t - t*(B x).1 := by
    unfold test mix
    rw [hx,hy]
    simp only [wedge]
    grind
  have hn : (1 : K) ≠ 0 := by
    intro h
    apply h2
    rw [h]
    grind
  have hd (t : K) : det (0,0,1) (t,0,0) (0,1,0) = t := by simp only [det,wedge]; grind
  by_cases hb : (B x).1 = 1
  · refine ⟨(0,0,1),(-1,0,0),(0,1,0),x,y,?_,?_⟩
    · rw [hd]
      have hneg (a : K) (ha : -a = 0) : a = 0 := by grind
      exact fun h => hn (hneg 1 h)
    · rw [he]
      have hroot (t : K) (h : (-1)*(-1)-(-1)*t = 0) : t = -1 := by grind
      exact fun h => h2 ((hroot _ h).symm.trans hb)
  · refine ⟨(0,0,1),(1,0,0),(0,1,0),x,y,?_,?_⟩
    · rw [hd]; exact hn
    · rw [he]; grind

theorem frame (h2 : (-1 : K) ≠ 1) (A B : V → Vec K)
    (h : (∀ a, ∃ x, A x = a) ∨ (∀ a, ∃ x, B x = a)) :
    ∃ (w u v : Vec K) (x y : V), det w u v ≠ 0 ∧ test A B u v x y ≠ 0 := by
  rcases h with ha|hb
  · exact first h2 A B ha
  obtain ⟨w,v,u,x,y,hd,ht⟩ := first h2 B A hb
  refine ⟨w,u,v,x,y,?_,?_⟩
  · have he : det w u v = -det w v u := by simp only [det,wedge]; grind
    rw [he]; grind
  · rwa [flip]

/-- При n=2r точках после проекции по [λ] оценка
размерности инцидентности строго меньше размерности пространства. -/
theorem incidence {n r bad total : Nat} (hr : 0 < r) (hn : 2*r ≤ n)
    (hc : bad + n ≤ total + (2*r - 1)) : bad < total := by omega

/-- Теорема 5, уравнение строгого образа в карте t. -/
theorem chart (x y z t : K) (n : Nat) :
    (t*x)^2 + (t*y)^2 + (t*z)^2 - t^(n+2) =
    t^2*(x^2 + y^2 + z^2 - t^n) := by
  rw [Semiring.pow_succ t (n+1),Semiring.pow_succ t n]
  grind

end Septic.StableFrames
