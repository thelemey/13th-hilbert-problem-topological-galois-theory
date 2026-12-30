import Septic.CurveIndexTrinomialRatio

/-! Записка 04. §4. Восстановление опорной метки из одного отношения. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}

def baseFromRatio (j : ℕ) (r : M) := (1-r^7)/(r^7-r^j)

theorem base_from_ratio {r : M} (hy : y ≠ 0) (hy' : y+1 ≠ 0) (hn : x ≠ y)
    (hj : x/y = r^j) (hs : (x+1)/(y+1) = r^7) :
    baseFromRatio j r = y := by
  have he := (div_eq_iff hy).mp hj
  have hu := (div_eq_iff hy').mp hs
  have hd : r^7-r^j ≠ 0 := by
    intro hd
    have hh := sub_eq_zero.mp hd
    rw [hh,mul_add,mul_one,← he] at hu
    have hr : r^j = 1 := (add_left_cancel hu).symm
    rw [hr,one_mul] at he
    exact hn he
  apply (div_eq_iff hd).mpr
  linear_combination hu - he

end Septic.CurveIndex
