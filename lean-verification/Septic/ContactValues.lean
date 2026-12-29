import Septic.ReciprocalChart
import Septic.ContactPattern
import Septic.NormalizedPoints

/-! Записка 51. Порядки совпадения меток с постоянными двойными отношениями. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}

theorem ord_anti (ha : a ≠ 0) (hb : b ≠ 0) (he : v a ≤ v b) :
    placeOrder v b ≤ placeOrder v a :=
  neg_le_neg ((WithZero.log_le_log (val_ne_zero v ha) (val_ne_zero v hb)).mpr he)

theorem sub_bound (ha : a ≠ 0) (hb : b ≠ 0) (hab : a-b ≠ 0) :
    min (placeOrder v a) (placeOrder v b) ≤ placeOrder v (a-b) := by
  rcases le_max_iff.mp (v.map_sub a b) with h|h
  · exact min_le_of_left_le (ord_anti hab ha h)
  exact min_le_of_right_le (ord_anti hab hb h)

theorem diagonal_symm (v : Valuation M ℤᵐ⁰) (a b : M) :
    diagonalOrder v a b = diagonalOrder v b a := by
  unfold diagonalOrder placeOrder
  rw [v.map_sub_swap,add_right_comm]

theorem diagonal_tri (hl : v d ≤ 1) (ha : 1 ≤ v (a-d)) (hb : 1 ≤ v (b-d)) (hc : 1 ≤ v (c-d))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    min (diagonalOrder v a c) (diagonalOrder v b c) ≤ diagonalOrder v a b := by
  rw [← recip_order hl ha hb (sub_ne_zero.mpr hab),← recip_order hl ha hc (sub_ne_zero.mpr hac),
    ← recip_order hl hb hc (sub_ne_zero.mpr hbc)]
  have he := sub_bound (v := v) (recip_sep (chart_ne ha) (chart_ne hc) (sub_ne_zero.mpr hac))
    (recip_sep (chart_ne hb) (chart_ne hc) (sub_ne_zero.mpr hbc))
    (by rw [sub_sub_sub_cancel_right];exact recip_sep (chart_ne ha) (chart_ne hb) (sub_ne_zero.mpr hab))
  rwa [sub_sub_sub_cancel_right] at he

noncomputable def contact (v : Valuation M ℤᵐ⁰) (t : Label → M) (i j : Label) :=
  diagonalOrder v (t i) (t j)

theorem contacts {k : Type} [Field k] [CharZero k] [Algebra k M] (ht : Function.Injective t)
    (hd : ∀ a ∈ crossField k t, a ∈ v.valuationSubring) : Contacts (contact v t) := by
  obtain ⟨z,hz,he⟩ := chart_center hd (univ.image t)
  have he' (i) := he (t i) (mem_image_of_mem t (mem_univ i))
  refine ⟨fun i j => diagonal_symm _ _ _,fun i j hij => diagonal_nonneg v (ht.ne hij),
    fun i j l hij hil hjl => diagonal_tri (hd _ hz) (he' i) (he' j) (he' l)
      (ht.ne hij) (ht.ne hil) (ht.ne hjl),?_⟩
  intro i j r l hij hrl hil hrj
  have hn := sub_ne_zero.mpr (ht.ne hij)
  have hm := sub_ne_zero.mpr (ht.ne hrl)
  have hu := sub_ne_zero.mpr (ht.ne hil)
  have hw := sub_ne_zero.mpr (ht.ne hrj)
  have hh := order_of_unit v (constant_unit hd (cross_mem k ht i j r l)
    (div_ne_zero (mul_ne_zero hn hm) (mul_ne_zero hu hw)))
  rw [cross,order_div v (mul_ne_zero hn hm) (mul_ne_zero hu hw),order_mul v hn hm,
    order_mul v hu hw] at hh
  unfold contact diagonalOrder
  omega

end Septic.Parameters
