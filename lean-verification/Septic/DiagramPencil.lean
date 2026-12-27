import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-! Записка 47. Уравнения пучка в явных координатах над произвольным
коммутативным кольцом, в том числе над кольцом первых струй. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R]

abbrev Row (R : Type) := Fin 3 → R
abbrev Form (R : Type) := Fin 3 → Row R

def quad (v : Row R) (z : R) : R := v 0 + v 1*z + v 2*z^2

def transpose (A : Form R) : Form R := fun i j => A j i

def specialize (A : Form R) (x : R) : Row R := fun j => quad (transpose A j) x

def atPair (A : Form R) (x t : R) : R := quad (specialize A x) t

def member (U V : Form R) (z : R) : Form R := fun i j => U i j + z * V i j

def normal (v w : Row R) : Row R :=
  ![v 1*w 2 - v 2*w 1, v 2*w 0 - v 0*w 2, v 0*w 1 - v 1*w 0]

def determinant (A : Form R) : R :=
  A 0 0 * normal (A 1) (A 2) 0 +
  A 0 1 * normal (A 1) (A 2) 1 +
  A 0 2 * normal (A 1) (A 2) 2

def rowNormal (A : Form R) := normal (A 0) (A 1)

def baseResultant (U V : Form R) : R :=
  let n := normal (U 2) (V 2)
  n 1 ^ 2 - n 0 * n 2

def nextResultant (U V : Form R) : R :=
  let n := normal (U 2) (V 2)
  let m := normal (U 1) (V 2) + normal (U 2) (V 1)
  2 * n 1 * m 1 - n 0 * m 2 - n 2 * m 0

theorem determinant_eq (A : Form R) : determinant A = (Matrix.of A).det := by
  rw [Matrix.det_fin_three]
  simp [determinant,normal]
  ring

theorem atPair_rows (A : Form R) (x t : R) :
    atPair A x t = quad (fun i => quad (A i) t) x := by
  simp only [atPair,quad,specialize,transpose]
  ring

theorem atPair_member (U V : Form R) (z x t : R) :
    atPair (member U V z) x t = atPair U x t + z * atPair V x t := by
  simp only [atPair,quad,specialize,transpose,member]
  ring

end Septic.Diagram
