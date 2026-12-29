import Septic.QuadraticContact

/-! Записка 51. Три обычные метки определяют, разветвлено ли отображение на бесконечности. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
variable {k : Type} [Field k] [Algebra k M]
namespace DegreeTwo
variable {R : DegreeTwo M}

theorem pole_lower (v : Valuation M ℤᵐ⁰) (a b : M)
    (he : diagonalOrder v a b = n) (hb : (poleOrder v b : ℤ) = n) :
    n ≤ (poleOrder v a : ℤ) := by
  by_contra! hn
  have hh : poleOrder v a < poleOrder v b := by omega
  rw [diagonal_symm,unequal_poles hh] at he
  omega

theorem triple (R : DegreeTwo M) (a b c : M) :
    R.A*(a-b)*(a-c)*(b-c) =
      (a-b)*R.pol a b - (a-c)*R.pol a c + (b-c)*R.pol b c := by
  unfold pol
  ring

theorem val_lt_ord (ha : a ≠ 0) (hb : b ≠ 0) (hh : placeOrder v a < placeOrder v b) : v b < v a :=
  lt_of_not_ge (fun he => hh.not_ge (ord_anti ha hb he))

theorem vanish_A (h : Good v R) (hab : (a-b)*R.pol a b ≠ 0)
    (hac : (a-c)*R.pol a c ≠ 0) (hbc : (b-c)*R.pol b c ≠ 0)
    (ha : n ≤ (poleOrder v a : ℤ)) (hb : n ≤ (poleOrder v b : ℤ)) (hc : n ≤ (poleOrder v c : ℤ))
    (hu : diagonalOrder v a b = n) (hw : diagonalOrder v a c = n) (hz : diagonalOrder v b c = n)
    (hl : n < m)
    (h₁ : m ≤ diagonalOrder v a b + poleOrder v a + poleOrder v b + placeOrder v (R.pol a b))
    (h₂ : m ≤ diagonalOrder v a c + poleOrder v a + poleOrder v c + placeOrder v (R.pol a c))
    (h₃ : m ≤ diagonalOrder v b c + poleOrder v b + poleOrder v c + placeOrder v (R.pol b c)) :
    R.A = 0 := by
  by_contra hn
  have h₄ := left_ne_zero_of_mul hab
  have h₅ := left_ne_zero_of_mul hac
  have h₆ := left_ne_zero_of_mul hbc
  let z := R.A*(a-b)*(a-c)*(b-c)
  have he : z ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hn h₄) h₅) h₆
  have hd : placeOrder v z = placeOrder v (a-b)+placeOrder v (a-c)+placeOrder v (b-c) := by
    unfold z
    rw [order_mul v (mul_ne_zero (mul_ne_zero hn h₄) h₅) h₆,
      order_mul v (mul_ne_zero hn h₄) h₅,order_mul v hn h₄,order_of_unit v (h.hA hn),zero_add]
  unfold diagonalOrder at *
  have hh : v ((a-b)*R.pol a b - (a-c)*R.pol a c + (b-c)*R.pol b c) < v z := by
    refine v.map_add_lt (v.map_sub_lt (val_lt_ord he hab ?_) (val_lt_ord he hac ?_))
      (val_lt_ord he hbc ?_)
    · rw [order_mul v h₄ (right_ne_zero_of_mul hab)];omega
    · rw [order_mul v h₅ (right_ne_zero_of_mul hac)];omega
    rw [order_mul v h₆ (right_ne_zero_of_mul hbc)];omega
  rw [← R.triple] at hh
  exact lt_irrefl _ hh


end DegreeTwo

end Septic.Parameters
