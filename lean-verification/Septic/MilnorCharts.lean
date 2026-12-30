/-! Записка 37, §§2–4 и 7. Число ветвей и три локальные карты.
Равенства записаны без деления на параметр склейки. -/
namespace Septic.MilnorCharts

theorem loss {g cycles defect h : Nat} (he : h = g + cycles + defect)
    (ht : 2 ≤ g + cycles) (hh : h ≤ 3) : defect ≤ 1 ∧ (h = 2 → defect = 0) := by
  omega

/-- Нижняя оценка для суммы попарных индексов пересечения. -/
theorem branches {b d : Nat} (hb : 1 ≤ b) (hi : b*(b-1) ≤ 2*d)
    (hl : d+1 = b+1) : (b = 1 ∧ d = 1) ∨ (b = 2 ∧ d = 2) ∨ (b = 3 ∧ d = 3) := by
  have h : b ≤ 3 := by
    by_cases h : b ≤ 3
    · exact h
    · have h' := Nat.mul_le_mul_left b (show 3 ≤ b-1 by omega)
      omega
  omega

def Models (a b : Nat) : Prop :=
  (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 2) ∨ (a = 3 ∧ b = 3)

/-- При проекции на X вклад конечных точек равен a(b−1),
вклад концов равен b−r. На форме вес p+q по модулю N. -/
theorem data {a b : Nat} (h : Models a b) :
    let N := Nat.lcm a b
    let r := Nat.gcd a b
    let p := b/r
    let q := a/r
    (N = 3 ∨ N = 4 ∨ N = 6) ∧ p*a = N ∧ q*b = N ∧
    2*b = a*(b-1) + (b-r) ∧ Nat.gcd (p+q) N = 1 ∧
    q*(b-1) = p+1 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

open Lean.Grind
variable {K : Type} [CommRing K]

/-- После замены x=z^p, y=z^q u(s) и zs=w получается параметр w^N. -/
theorem plumbing {a b : Nat} (h : Models a b) (z s w u : K)
    (hw : z*s = w) (hu : u^b = s^(Nat.lcm a b) - 1) :
    (z^(b / Nat.gcd a b))^a + (z^(a / Nat.gcd a b)*u)^b = w^(Nat.lcm a b) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change u^2 = s^6 - 1 at hu
    change (z^2)^3 + (z^3*u)^2 = w^6
    grind
  · change u^2 = s^4 - 1 at hu
    change (z^1)^4 + (z^2*u)^2 = w^4
    grind
  · change u^3 = s^3 - 1 at hu
    change (z^1)^3 + (z^1*u)^3 = w^3
    grind

theorem overlap {a b : Nat} (h : Models a b) (z s w u X Y : K)
    (hw : z*s = w) (hx : s^(b / Nat.gcd a b)*X = 1)
    (hy : s^(a / Nat.gcd a b)*Y = u) :
    w^(b / Nat.gcd a b)*X = z^(b / Nat.gcd a b) ∧
    w^(a / Nat.gcd a b)*Y = z^(a / Nat.gcd a b)*u := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change s^2*X = 1 at hx
    change s^3*Y = u at hy
    change w^2*X = z^2 ∧ w^3*Y = z^3*u
    grind
  · change s^1*X = 1 at hx
    change s^2*Y = u at hy
    change w^1*X = z^1 ∧ w^2*Y = z^2*u
    grind
  · change s^1*X = 1 at hx
    change s^1*Y = u at hy
    change w^1*X = z^1 ∧ w^1*Y = z^1*u
    grind

/-- Если на одном активном меридиане граничный образ ненулевой,
то равенство размерностей получается для каждого активного меридиана. -/
theorem saturation {ι : Type} {d r : Nat} (D L : ι → Nat)
    (hl : ∀ i, L i = 2*d) (hi : ∀ i, L i ≤ r)
    (hd : ∀ i, D i = 0 ∨ d ≤ D i)
    (ho : ∀ i, r + 2 * D i ≤ 4*d)
    (hn : ∃ i, D i ≠ 0) : r = 2*d ∧ ∀ j, L j = r := by
  obtain ⟨i,hi'⟩ := hn
  have h := (hd i).resolve_left hi'
  have hu := ho i
  have he := hi i
  rw [hl] at he
  exact ⟨by omega, fun j => by rw [hl]; omega⟩

end Septic.MilnorCharts
