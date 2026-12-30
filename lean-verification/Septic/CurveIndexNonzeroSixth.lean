import Septic.CurveIndexSimpleCoordinate
import Septic.CostInverseSum

/-! Записка 04. §4. Коэффициент e₆ не может занулиться, если произведение координат имеет простой нуль. -/
namespace Septic.CurveIndex
open Finset MulAction Price
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
    {x : Fin 7 → D} {H : Type} [Group H] [MulAction H (Point k D)]

theorem inv_sum_unit (hn : ∀ i, x i ≠ 0) (w : Point k D)
    (hu : ∀ i, i ≠ 0 → w.val (x 0 / x i) < 1) : Cost.invSum x ≠ 0 := by
  intro he
  have hh : ∑ i, x 0 / x i = 0 := by
    rw [Cost.invSum] at he
    simp only [div_eq_mul_inv,← mul_sum,he,mul_zero]
  have hl := w.val.map_sum_lt (s:=univ.erase 0) (f:=fun i => x 0 / x i)
    one_ne_zero (fun i hi => hu i (mem_erase.mp hi).1)
  rw [← add_sum_erase _ _ (mem_univ 0),div_self (hn 0)] at hh
  rw [eq_neg_of_add_eq_zero_right hh,w.val.map_neg,map_one] at hl
  exact lt_irrefl _ hl

theorem sixth_of_sum (hn : ∀ i, x i ≠ 0) (hu : Cost.invSum x ≠ 0) :
    Elementary.e x 6 ≠ 0 := by
  have hg : (pointsPolynomial univ x).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero,pointsPolynomial,Polynomial.eval_prod]
    exact prod_ne_zero_iff.mpr (fun i _ => by simp [hn i])
  have he : (pointsPolynomial univ x).coeff 1 ≠ 0 := by
    rw [Cost.invSum_coeff hn]
    exact mul_ne_zero (neg_ne_zero.mpr hu) hg
  have hr : (Cost.rev x).coeff 6 = (pointsPolynomial univ x).coeff 1 :=
    Cost.rev_coeff x (by decide)
  rw [← hr,Cost.rev_eval D x (by decide),Elementary.eval_e] at he
  exact right_ne_zero_of_mul he

theorem sixth_nonzero [Finite H] [CharZero D] [IsAlgClosed k]
    (h : CurveField k D) (hd : Degree k f m)
    (hs : SignedCoordinates (k:=k) H f x) (hz : ∀ i, x i ≠ 0)
    (ho : SevenLengths H (Point k D) true 2520) (hp : 0 < m) (hu : m < 120) :
    Elementary.e x 6 ≠ 0 := by
  obtain ⟨T,_,he⟩ := zeros_degree h hd (hz 0) (hs.1 0)
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero (he.trans_ne hp.ne')
  exact sixth_of_sum hz (inv_sum_unit hz w (coordinate_ratio hs.1 hz w
    (Nat.pos_of_ne_zero hw) (simple_product h hd hs hz ho hp hu w)))

end Septic.CurveIndex
