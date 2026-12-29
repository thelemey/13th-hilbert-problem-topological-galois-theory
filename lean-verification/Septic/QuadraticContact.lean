import Septic.QuadraticNorm
import Septic.SquareDistance

/-! Записка 51. Сравнение полюсов и диагоналей с билинейной формой двух прообразов. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
variable {k : Type} [Field k] [Algebra k M]
namespace DegreeTwo
variable {R : DegreeTwo M}

theorem log_max (v : Valuation M ℤᵐ⁰) (a : M) :
    (max (v a) 1).log = (poleOrder v a : ℤ) := by
  rcases le_or_gt (v a) 1 with h|h
  · rw [max_eq_right h,WithZero.log_one]
    have hn := order_nonneg _ h
    unfold poleOrder
    omega
  rw [max_eq_left h.le]
  have hn := order_of_pole _ h
  unfold poleOrder placeOrder at *
  omega

theorem Good.order (h : Good v R) (hd : R.den p ≠ 0) (he : R.den p*q = R.num p) :
    (poleOrder v q : ℤ) = 2*poleOrder v p + placeOrder v (R.den p) := by
  have hh := h.norm p
  rw [← he,map_mul,show max (v (R.den p)*v q) (v (R.den p)) = v (R.den p)*max (v q) 1 by
    rcases le_total (v q) 1 with hq|hq
    · have hq' := mul_le_mul_of_nonneg_left hq (WithZero.zero_le (v (R.den p)))
      rw [mul_one] at hq'
      rw [max_eq_right hq,max_eq_right hq',mul_one]
    have hq' := mul_le_mul_of_nonneg_left hq (WithZero.zero_le (v (R.den p)))
    rw [mul_one] at hq'
    rw [max_eq_left hq,max_eq_left hq'],sq] at hh
  have hn (a) : max (v a) 1 ≠ 0 := (zero_lt_one.trans_le (le_max_right _ _)).ne'
  have hu := congrArg WithZero.log hh
  rw [WithZero.log_mul (val_ne_zero v hd) (hn q),WithZero.log_mul (hn p) (hn p),
    log_max,log_max] at hu
  unfold placeOrder
  omega

theorem Matches.coeff (h : R.Matches x t) (i j : Label) :
    (x i - x j) * R.pol (x i) (x j) =
      R.den (x i) * R.den (x j) * ((t i)^2-(t j)^2) := by
  rw [← R.diff,← h.2.1,← h.2.1]
  ring

theorem Matches.nonzero (h : R.Matches x t) (hij : i ≠ j) :
    (x i - x j) * R.pol (x i) (x j) ≠ 0 :=
  (h.coeff i j).trans_ne (mul_ne_zero (mul_ne_zero (h.1 _) (h.1 _))
    (sub_ne_zero.mpr (h.2.2.ne hij)))

theorem Matches.contact_le (h : R.Matches x t) (hv : Good v R) (hij : i ≠ j) :
    contact v t i j ≤ contact v x i j + poleOrder v (x i) +
      poleOrder v (x j) + placeOrder v (R.pol (x i) (x j)) := by
  have hn := h.nonzero hij
  have hh := congrArg (placeOrder v) (h.coeff i j)
  rw [order_mul v (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    order_mul v (mul_ne_zero (h.1 _) (h.1 _)) (sub_ne_zero.mpr (h.2.2.ne hij)),
    order_mul v (h.1 _) (h.1 _)] at hh
  refine (square_le v (a:=t i) (b:=t j) (h.2.2.ne hij)).trans ?_
  unfold contact diagonalOrder
  rw [hv.order (h.1 i) (h.2.1 i),hv.order (h.1 j) (h.2.1 j)]
  omega


end DegreeTwo

end Septic.Parameters
