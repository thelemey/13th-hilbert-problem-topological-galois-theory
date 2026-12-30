import Septic.CurveIndexTrinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Записка 04. §4. Восстановление проективной точки из нормированных меток. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
variable {u v : M}

def mark (j : ℕ) (u v x : M) := u/v * x^j
def modulus (j : ℕ) (u v : M) := (u/v)^7 * (-v)^j

def TrinomialRoot (j : ℕ) (u v x : M) := x^7 + u*x^j + v = 0

theorem TrinomialRoot.power (h : TrinomialRoot j u v x) (hv : v ≠ 0) :
    x^7 = -v * (mark j u v x + 1) := by
  rw [TrinomialRoot] at h
  unfold mark
  field_simp
  linear_combination h

theorem TrinomialRoot.marked (h : TrinomialRoot j u v x) (hv : v ≠ 0) :
    OnPencil j (modulus j u v) (mark j u v x) := by
  change (u/v * x^j)^7 = (u/v)^7 * (-v)^j * (mark j u v x + 1)^j
  rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul,h.power hv,mul_pow,mul_assoc]

theorem TrinomialRoot.ne (h : TrinomialRoot j u v x) (hj : 0 < j) (hv : v ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  simp [TrinomialRoot,zero_pow hj.ne',hv] at h

theorem mark_ratio (j : ℕ) (hu : u ≠ 0) (hv : v ≠ 0) (x y : M) :
    mark j u v x / mark j u v y = (x/y)^j := by
  rw [mark,mark,mul_div_mul_left _ _ (div_ne_zero hu hv),div_pow]

theorem shifted_ratio (hv : v ≠ 0) (hx : TrinomialRoot j u v x)
    (hy : TrinomialRoot j u v y) :
    (mark j u v x + 1) / (mark j u v y + 1) = (x/y)^7 := by
  rw [div_pow,hx.power hv,hy.power hv,mul_div_mul_left _ _ (neg_ne_zero.mpr hv)]

def recoverRatio (j : ℕ) (a b : M) :=
  if j = 1 then a/b else ((a+1)/(b+1)) / (a/b)^3

theorem ratio_from_marks (hj : j = 1 ∨ j = 2) (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : TrinomialRoot j u v x) (hy : TrinomialRoot j u v y) :
    recoverRatio j (mark j u v x) (mark j u v y) = x/y := by
  rcases hj with rfl|rfl
  · rw [recoverRatio,if_pos rfl,mark_ratio 1 hu hv,pow_one]
  rw [recoverRatio,if_neg (by decide : 2 ≠ 1),mark_ratio 2 hu hv,shifted_ratio hv hx hy,
    ← pow_mul,show 2*3 = 6 from rfl,show 7 = 6+1 from rfl,pow_succ,mul_div_cancel_left₀]
  exact pow_ne_zero _ (div_ne_zero (hx.ne (by decide) hv) (hy.ne (by decide) hv))

end Septic.CurveIndex
