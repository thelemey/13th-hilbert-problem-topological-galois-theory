/-! Записка 47, §2. Нормальные формы двух квадратичных стрелок
при общем значении ветвления на бесконечности. -/
namespace Septic.DiagramNode
open Lean.Grind
variable {K : Type} [CommRing K]

/-- Если оставшиеся значения ветвления различны, нормируем их в 0 и 1.
Аффинная часть x²-y²=1 параметризуется обратимым p с обратным q. -/
def conic (x y : K) := x^2-y^2 = 1

theorem affine {h : K} (hh : 2*h = 1) (x y : K) :
    conic x y ↔ ∃ p q : K, p*q = 1 ∧ x = h*(p+q) ∧ y = h*(p-q) := by
  unfold conic
  constructor
  · intro ht
    exact ⟨x+y,x-y,by grind,by grind,by grind⟩
  · rintro ⟨p,q,hp,rfl,rfl⟩
    calc
      _ = (2*h)^2*(p*q) := by grind
      _ = 1 := by rw [hh,hp]; grind

theorem recover {h : K} (hh : 2*h = 1) (p q : K) :
    h*(p+q)+h*(p-q) = p ∧ h*(p+q)-h*(p-q) = q := by
  constructor <;> grind

/-- Уравнение в карте u=1/x, v=1/y. -/
def localEq (u v : K) := v^2-u^2-u^2*v^2

theorem overlap (x y u v : K) (hx : x*u = 1) (hy : y*v = 1) :
    localEq u v = u^2*v^2*(x^2-y^2-1) := by
  unfold localEq
  calc
    _ = (x*u)^2*v^2-(y*v)^2*u^2-u^2*v^2 := by rw [hx,hy]; grind
    _ = _ := by grind

theorem cone (a b t : K) :
    localEq (t*a) (t*b) = t^2*((b-a)*(b+a) - t^2*a^2*b^2) := by
  unfold localEq
  grind

/-- После раздутия в карте u=w v уравнение строгого преобразования
имеет вид 1-w²-w²v²=0. -/
def strict (w v : K) := 1-w^2-w^2*v^2
theorem transform (w v : K) : localEq (w*v) v = v^2*strict w v := by
  unfold localEq strict
  grind

theorem unitSlope {w v : K} (h : strict w v = 0) : w*(w*(1+v^2)) = 1 := by
  unfold strict at h
  grind

theorem expansion (w v a b t : K) :
    strict (w+t*a) (v+t*b) = strict w v - 2*t*(w*a*(1+v^2)+w^2*v*b)
      - t^2*(a^2*(1+v^2)+4*w*a*v*b+w^2*b^2+
        2*t*(a^2*v*b+w*a*b^2)+t^2*a^2*b^2) := by
  unfold strict
  grind

section
variable {F : Type} [Field F]

theorem same (x y : F) : x^2 = y^2 ↔ x = y ∨ x = -y := by
  constructor
  · intro he
    have hh : (x-y)*(x+y) = 0 := by grind
    rcases Field.of_mul_eq_zero hh with h|h
    · exact Or.inl (by grind)
    · exact Or.inr (by grind)
  · rintro (rfl|rfl) <;> grind

theorem boundary {u v : F} (h : localEq u v = 0) :
    u = 0 ↔ v = 0 := by
  unfold localEq at h
  constructor
  · intro he
    have hz : v*v = 0 := by grind
    exact (Field.of_mul_eq_zero hz).elim id id
  · intro he
    have hz : u*u = 0 := by grind
    exact (Field.of_mul_eq_zero hz).elim id id

theorem exceptional (w : F) : strict w 0 = 0 ↔ w = 1 ∨ w = -1 := by
  rw [← same]
  unfold strict
  constructor <;> intro he <;> grind

/-- Вторая карта не добавляет направления v=0, u≠0. В первой
обе точки различны и производная по w обратима. -/
theorem branches (h2 : (2 : F) ≠ 0) :
    (1 : F) ≠ -1 ∧ (∀ a : F, (0-a)*(0+a) = 0 → a = 0) ∧
    ∀ w : F, strict w 0 = 0 → -2*w ≠ 0 := by
  refine ⟨?_,?_,?_⟩
  · intro he
    exact h2 (by grind)
  · intro a ha
    have hz : a*a = 0 := by grind
    exact (Field.of_mul_eq_zero hz).elim id id
  · intro w hw he
    rcases (exceptional w).mp hw with h|h <;> apply h2 <;> grind

end
end Septic.DiagramNode
