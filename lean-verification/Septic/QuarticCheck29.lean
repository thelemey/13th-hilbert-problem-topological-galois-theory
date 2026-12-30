import Septic.QuarticCheck53

/-! Записка 63, §§4–5. Многочлены записаны списками от младших степеней
к старшим. Входом служат четыре явных списка коэффициентов h по модулю
29², полученных из матриц умножения. Их происхождение проверяется отдельно. -/

namespace Septic.QuarticCheck29
open QuarticCheck53 (Poly add mul scale deriv)

def congr (m : Nat) (p q : Poly) : Bool :=
  (add p (scale (m-1) q)).all fun i => i % m == 0

def bezout (p q a b : Poly) := congr 29 (add (mul p a) (mul q b)) [1]

def f : Poly := [1,24,18,2,0,0,0,1]
def g : Poly := [28,28,16,1]
def h : Poly := [17,27,24,0,28,28,12,23,14,23,15,12,15,17,2,14,25,1,25,17,9,5,6,8,1]
def u : Poly := [17,22,14,14,25,5,21,5,16,23,17,13,11,11,14,22,27,5,1]
def v : Poly := [2,8,24,23,26,4,13,23,11,17,21,24,21,8,26,13,17,28,21,3,24]

/-- Тождества Безу для септики, общего делителя и второй производной. -/
theorem simple_septic :
    bezout f (deriv f) [18,26,21,5,27,15] [15,14,11,26,20,21,2] = true := by
  decide +kernel

theorem simple_cubic :
    bezout g (deriv g) [19,23] [9,14,2] = true := by
  decide +kernel

theorem ordinary :
    bezout g (deriv (deriv h))
      [23,9,20,13,27,26,16,0,15,5,22,14,19,11,23,14,21,24,5,26,25,16] [15,20,13] = true := by
  decide +kernel

/-- h = g²u, h′ = gv и (gu,v) = 1. -/
theorem factors :
    congr 29 h (mul g (mul g u)) = true ∧
    congr 29 (deriv h) (mul g v) = true ∧
    bezout (mul g u) v
      [10,20,1,27,19,15,1,6,25,10,25,10,28,2,28,28,11,25,19,26]
      [13,23,0,7,28,21,11,2,17,4,16,28,16,4,1,28,2,4,22,21,11] = true := by
  decide +kernel

def base : Poly := [17,665,401,464,173,376,650,632,333,545,653,186,537,75,147,362,286,320,489,597,473,179,412,675,1]
def shiftA : Poly := [17,375,662,174,695,347,592,835,449,516,305,418,44,539,669,188,83,784,547,191,38,817,383,182,1]
def shiftB : Poly := [568,839,749,725,202,173,737,632,188,342,479,157,595,278,234,72,663,1,112,800,241,585,209,182,1]
def shiftC : Poly := [278,549,82,203,347,376,418,168,130,574,653,476,305,539,31,797,228,407,489,75,415,527,383,356,1]

/-- Проверка без деления в кольце с делителями нуля.
Q − base ≡ 29 (g ⋅ quotient + row) по модулю 841. -/
def rowCheck (Q quotient row : Poly) :=
  congr 841 Q (add base (scale 29 (add (mul g quotient) row)))

theorem lift_base : congr 29 base h = true := by decide +kernel

theorem derivative_rows :
    rowCheck shiftA [7,18,27,17,9,1,17,1,7,27,11,14,3,13,2,12,11,22,19,10,12] [7,15,0] = true ∧
    rowCheck shiftB [28,17,16,14,26,18,3,21,21,6,9,22,10,25,9,5,6,7,20,4,12] [18,22,3] = true ∧
    rowCheck shiftC [21,27,9,18,2,5,24,16,3,15,20,10,14,5,1,20,3,25,14,1,18] [1,15,8] = true := by
  decide +kernel

theorem determinant :
    ((7 : Int)*(22*8-3*15) - 15*(18*8-3*1) + 0*(18*15-22*1)) % 29 = 20 := by
  decide +kernel

end Septic.QuarticCheck29
