import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Ring

/-! Записка 04. §4. Уравнение проективно нормированной метки для обоих трёхчленов. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}

noncomputable def pencil (j : ℕ) (s : M) : M[X] := X^7 - C s * (X+1)^j

def OnPencil (j : ℕ) (s x : M) := x^7 = s * (x+1)^j

theorem pencil_eval (j : ℕ) (s x : M) :
    (pencil j s).eval x = x^7 - s*(x+1)^j := by simp [pencil]

theorem pencil_root : (pencil j s).IsRoot x ↔ OnPencil j s x := by
  rw [IsRoot.def,pencil_eval,sub_eq_zero];rfl

theorem pencil_map {N : Type} [Field N] (f : M →+* N) (j : ℕ) (s : M) :
    (pencil j s).map f = pencil j (f s) := by simp [pencil]

theorem pencil_small (hj : j < 7) (s : M) :
    (C s * (X+1)^j).degree < (X^7 : M[X]).degree := by
  apply degree_lt_degree
  apply lt_of_le_of_lt (natDegree_mul_le)
  rw [natDegree_C,natDegree_pow,show (X+1:M[X]) = X+C 1 by rw [map_one],
    natDegree_X_add_C,natDegree_X_pow,mul_one,zero_add]
  exact hj

theorem pencil_monic (hj : j < 7) (s : M) : (pencil j s).Monic :=
  ((monic_X (R:=M)).pow 7).sub_of_left (pencil_small hj s)

theorem pencil_degree (hj : j < 7) (s : M) : (pencil j s).natDegree = 7 :=
  (natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt (pencil_small hj s))).trans
    (natDegree_X_pow 7)

theorem OnPencil.shift (h : OnPencil j s x) (hj : 0 < j) : x+1 ≠ 0 := by
  intro he
  rw [OnPencil,he,zero_pow hj.ne',mul_zero] at h
  rw [pow_eq_zero h,zero_add] at he
  exact one_ne_zero he

theorem OnPencil.nonzero (h : OnPencil j s x) (hs : s ≠ 0) : x ≠ 0 := by
  rintro rfl
  simp [OnPencil] at h
  exact hs h.symm

theorem OnPencil.solve (h : OnPencil j s x) (hj : 0 < j) :
    s = x^7 / (x+1)^j := (eq_div_iff (pow_ne_zero _ (h.shift hj))).mpr (Eq.symm h)

end Septic.CurveIndex
