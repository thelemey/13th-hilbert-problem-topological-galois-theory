import Septic.RelationPencil
import Septic.SepticGroup

/-! Записка 41, §12. Семь коэффициентов остатка для общей септики.
Строки матрицы индексируются степенями x, столбцы степенями
y = x⁴+x³+1. -/
namespace Septic.Sharp
open Polynomial

variable {R : Type} [CommRing R]

def exampleValue (x : R) := x^4 + x^3 + 1

def rows (a b c : R) (U : Mat3 R) : Fin 7 → R := ![
  U 0 0 + U 0 1 - U 0 2 - U 1 2,
  (-2*c-1)*U 0 2 + U 1 0 + U 1 1 + (-c-1)*U 1 2 - U 2 2,
  (-2*b-c)*U 0 2 + (-b-2*c-1)*U 1 2 + U 2 0 + U 2 1 + (-c-1)*U 2 2,
  U 0 1 + (-2*a-b+2)*U 0 2 + (-a-2*b-c)*U 1 2 + (-b-2*c-1)*U 2 2,
  U 0 1 + (2-a)*U 0 2 + U 1 1 + (-2*a-b+2)*U 1 2 + (-a-2*b-c)*U 2 2,
  U 1 1 + (2-a)*U 1 2 + U 2 1 + (-2*a-b+2)*U 2 2,
  U 0 2 + U 2 1 + (2-a)*U 2 2]

def quotientPart (x : R) (U : Mat3 R) :=
  (x+2)*(U 0 2+U 1 2*x+U 2 2*x^2)+U 1 2+U 2 2*x

variable {E M : Type} [Field E] [Field M] [Algebra E M]

set_option maxHeartbeats 600000 in
theorem remainder (a b c : E) (U : Mat3 E) (x : M) :
    relationMap E x (exampleValue x) U =
      (∑ i : Fin 7, rows a b c U i • x^i.val) +
        f (algebraMap E M a) (algebraMap E M b) (algebraMap E M c) x *
          quotientPart x ((algebraMap E M).mapMatrix U) := by
  change (∑ i, ∑ j, U i j • (x^i.val * exampleValue x ^ j.val)) = _
  simp [Fin.sum_univ_succ,Algebra.smul_def,rows,f,exampleValue,quotientPart,map_ofNat]
  ring

theorem rows_iff {a b c : E} {x : M} (hd : (minpoly E x).natDegree = 7)
    (hx : f (algebraMap E M a) (algebraMap E M b) (algebraMap E M c) x = 0) (U : Mat3 E) :
    relationMap E x (exampleValue x) U = 0 ↔ rows a b c U = 0 := by
  rw [remainder a b c,hx,zero_mul,add_zero]
  have hi := linearIndependent_pow (K := E) x
  rw [hd] at hi
  constructor
  · intro he
    exact funext (Fintype.linearIndependent_iff.mp hi _ he)
  · intro he
    simp [he]

end Septic.Sharp
