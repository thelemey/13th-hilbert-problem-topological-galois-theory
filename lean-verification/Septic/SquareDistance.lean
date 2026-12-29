import Septic.ContactValues

/-! Записка 51. Разложение кратности совпадения квадратов на две диагонали. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}

theorem pole_square (v : Valuation M ℤᵐ⁰) (a : M) :
    (poleOrder v (a^2) : ℤ) = 2*poleOrder v a := by
  by_cases hn : a = 0
  · simp [hn,poleOrder,placeOrder]
  unfold poleOrder
  rw [order_square v hn]
  omega

theorem pole_neg (v : Valuation M ℤᵐ⁰) (a : M) : poleOrder v (-a) = poleOrder v a := by
  rw [poleOrder,placeOrder,v.map_neg,poleOrder,placeOrder]

theorem square_split (v : Valuation M ℤᵐ⁰) (h : a^2 ≠ b^2) :
    diagonalOrder v (a^2) (b^2) = diagonalOrder v a b + diagonalOrder v a (-b) := by
  have he : a^2-b^2 = (a-b)*(a- -b) := by ring
  have hn := he.symm.trans_ne (sub_ne_zero.mpr h)
  unfold diagonalOrder
  rw [he,order_mul v (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    pole_square,pole_square,pole_neg]
  ring

theorem square_le (v : Valuation M ℤᵐ⁰) (h : a^2 ≠ b^2) :
    diagonalOrder v a b ≤ diagonalOrder v (a^2) (b^2) := by
  rw [square_split v h]
  exact le_add_of_nonneg_right (diagonal_nonneg v (by intro hh; rw [hh,neg_sq] at h; contradiction))

theorem diagonal_neg (v : Valuation M ℤᵐ⁰) (a b : M) :
    diagonalOrder v (-a) (-b) = diagonalOrder v a b := by
  unfold diagonalOrder
  rw [pole_neg,pole_neg,neg_sub_neg,placeOrder,v.map_sub_swap,placeOrder]

theorem reflected (h : v 2 = 1) (ha : a ≠ 0) :
    diagonalOrder v a (-a) = |placeOrder v a| := by
  have ht : (2:M) ≠ 0 := fun hh => zero_ne_one (by rw [← h,hh,map_zero])
  rw [diagonalOrder,sub_neg_eq_add,← two_mul,order_mul v ht ha,order_of_unit v h,pole_neg]
  rw [abs_eq_max_neg]
  unfold poleOrder
  omega

theorem unequal_poles (h : poleOrder v b < poleOrder v a) :
    diagonalOrder v a b = poleOrder v b := by
  unfold diagonalOrder poleOrder at *
  have ha : a ≠ 0 := by
    intro he
    simp [he,placeOrder] at h
  have hv : v b < v a := by
    by_contra! hh
    have hb : b ≠ 0 := by
      intro he
      rw [he,map_zero] at hh
      exact val_ne_zero v ha (hh.antisymm (WithZero.zero_le _))
    have hr := ord_anti ha hb hh
    omega
  have he : v (a-b) = v a := by
    apply v.map_eq_of_sub_lt
    rw [sub_right_comm,sub_self,zero_sub,v.map_neg]
    exact hv
  have hh : placeOrder v (a-b) = placeOrder v a := by rw [placeOrder,he,placeOrder]
  omega

end Septic.Parameters
