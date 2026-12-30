/-! Записка 11, §6. Элементарные симметрические функции символов.
Сложение и умножение происходят в коммутативном кольце характеристики
два. Для классов первой степени отдельно требуется нулевой квадрат. -/
namespace Septic.LocalSymbols
open Lean.Grind
variable {K : Type} [CommRing K]

def first : List K → K
  | [] => 0
  | x :: xs => x + first xs

def second : List K → K
  | [] => 0
  | x :: xs => x*first xs + second xs

def third : List K → K
  | [] => 0
  | x :: xs => x*second xs + third xs

variable (h2 : (2 : K) = 0)
include h2

theorem relation (xs : List K) (h : ∀ a ∈ xs, a^2 = 0) :
    (first xs)^2 = 0 ∧ third xs = first xs * second xs := by
  induction xs with
  | nil => simp only [first,second,third]; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    obtain ⟨hf,ht⟩ := ih (fun a ha => h a (by simp [ha]))
    rw [first,second,third,ht]
    constructor
    · have he : (x+first xs)^2 = x^2+2*x*first xs+(first xs)^2 := by grind
      rw [he,hx,h2,hf]
      grind
    · have he : (x+first xs)*(x*first xs+second xs) =
          x^2*first xs + x*(first xs)^2 + (x*second xs + first xs*second xs) := by grind
      rw [he,hx,hf]
      grind

theorem sign (xs : List K) (h : ∀ a ∈ xs, a^2 = 0) (hs : first xs = 0) :
    third xs = 0 := by
  rw [(relation h2 xs h).2,hs,Semiring.zero_mul]

omit h2 in
theorem three (x y z : K) : third [x,y,z] = x*y*z := by
  simp only [third,second,first]
  grind

/-- Две одинаковые записи сокращаются одновременно во всех степенях
полного класса. Возведение единицы плюс класс в чётную степень
реализуется группировкой по таким парам. -/
theorem cancel (x : K) (hx : x^2 = 0) : (1+x)*(1+x) = 1 := by
  calc
    _ = 1+2*x+x^2 := by grind
    _ = 1 := by rw [h2,hx]; grind

theorem repeated (x y z : K) (hx : x^2 = 0) (hy : y^2 = 0) (hz : z^2 = 0) :
    (1+x)^6*(1+y)^4*(1+z)^2 = 1 := by
  have he (a b c : K) : a^6*b^4*c^2 = (a*a)^3*(b*b)^2*(c*c) := by grind
  rw [he,cancel h2 x hx,cancel h2 y hy,cancel h2 z hz]
  grind

end Septic.LocalSymbols
