import Septic.CurveIndexTrinomialRatio

/-! Записка 04. §4. Явное обращение нормировки обоих трёхчленов. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}

def liftMark (j : ℕ) (x : M) := if j = 1 then x else (x+1)/x^3
def liftU (j : ℕ) (s : M) := if j = 1 then -s else -(s^2)⁻¹
def liftV (j : ℕ) (s : M) := if j = 1 then -s else -(s^3)⁻¹

theorem lift_coefficients (j : ℕ) (hs : s ≠ 0) : liftU j s ≠ 0 ∧ liftV j s ≠ 0 := by
  unfold liftU liftV
  split_ifs <;> simp [hs]

theorem OnPencil.lift_square (h : OnPencil 2 s x) (hs : s ≠ 0) :
    liftMark 2 x ^ 2 = x / s := by
  have hn := h.nonzero hs
  rw [liftMark,if_neg (by decide : 2 ≠ 1)]
  field_simp
  unfold OnPencil at h
  linear_combination -h

theorem OnPencil.lift_root (h : OnPencil j s x) (hj : j = 1 ∨ j = 2) (hs : s ≠ 0) :
    TrinomialRoot j (liftU j s) (liftV j s) (liftMark j x) := by
  rcases hj with rfl|rfl
  · simp only [TrinomialRoot,liftMark,liftU,liftV,if_true,pow_one]
    rw [show x^7 = s*(x+1)^1 from h];ring
  have hn := h.nonzero hs
  rw [TrinomialRoot,show 7 = 2*3+1 from rfl,pow_succ,pow_mul,h.lift_square hs]
  simp only [liftMark,liftU,liftV,if_neg (by decide : 2 ≠ 1)]
  field_simp
  ring

theorem OnPencil.lift_inverse (h : OnPencil j s x) (hj : j = 1 ∨ j = 2) (hs : s ≠ 0) :
    mark j (liftU j s) (liftV j s) (liftMark j x) = x := by
  rcases hj with rfl|rfl
  · simp [mark,liftU,liftV,liftMark,hs]
  rw [mark,h.lift_square hs]
  simp only [liftU,liftV,if_neg (by decide : 2 ≠ 1)]
  field_simp

end Septic.CurveIndex
