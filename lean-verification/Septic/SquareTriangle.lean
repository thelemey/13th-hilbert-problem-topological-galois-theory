import Septic.SquareDistance

/-! Записка 51. Сравнение трёх пар после возведения в квадрат. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}

def Ultra (v : Valuation M ℤᵐ⁰) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    min (diagonalOrder v a c) (diagonalOrder v b c) ≤ diagonalOrder v a b

theorem ultra {k : Type} [Field k] [CharZero k] [Algebra k M] {D : IntermediateField k M}
    (hd : ∀ a ∈ D, a ∈ v.valuationSubring) : Ultra v := by
  intro a b c hab hac hbc
  obtain ⟨z,hz,he⟩ := chart_center hd {a,b,c}
  exact diagonal_tri (hd _ hz) (he a (by simp)) (he b (by simp)) (he c (by simp)) hab hac hbc

theorem opposite (h : a^2 ≠ b^2) : a ≠ -b := by
  intro he
  rw [he,neg_sq] at h
  contradiction

theorem neg_ne (h : v 2 = 1) (ha : a ≠ 0) : a ≠ -a := by
  have ht : (2:M) ≠ 0 := fun hh => zero_ne_one (by rw [← h,hh,map_zero])
  intro he
  apply mul_ne_zero ht ha
  rw [two_mul,← sub_neg_eq_add,sub_eq_zero]
  exact he

theorem split_three (h : Ultra v) (hab : a^2 ≠ b^2) (hac : a^2 ≠ c^2) (hbc : b^2 ≠ c^2)
    (hu : diagonalOrder v a b = n) (hw : diagonalOrder v a c = n)
    (hz : diagonalOrder v b c = n) (hr : m ≤ diagonalOrder v (a^2) (b^2))
    (hs : m ≤ diagonalOrder v (a^2) (c^2)) : m ≤ 2*n := by
  have hn := h (-b) (-c) a (mt neg_inj.mp (fun he => hbc (by rw [he])))
    (opposite hab).symm (opposite hac).symm
  rw [diagonal_neg,hz,diagonal_symm v (-b),diagonal_symm v (-c)] at hn
  rw [square_split v hab,hu] at hr
  rw [square_split v hac,hw] at hs
  exact (show m ≤ n + min (diagonalOrder v a (-b)) (diagonalOrder v a (-c)) by
    rw [add_min]; exact le_min hr hs).trans (by rw [two_mul]; exact add_le_add_left hn _)

theorem split_top (h : Ultra v) (h2 : v 2 = 1) (ha : a ≠ 0) (hab : a^2 ≠ b^2)
    (hu : diagonalOrder v a b = n) (hs : n < diagonalOrder v (a^2) (b^2))
    (hn : 0 < n) : placeOrder v a ≠ 0 := by
  have he := h a (-a) b (neg_ne h2 ha) (fun he => hab (by rw [he])) (opposite hab.symm).symm
  have hh : diagonalOrder v (-a) b = diagonalOrder v a (-b) := by
    simpa only [neg_neg] using diagonal_neg v a (-b)
  rw [hu,hh,reflected h2 ha] at he
  rw [square_split v hab,hu] at hs
  intro hz
  rw [hz,abs_zero] at he
  exact (lt_min hn (by omega)).not_ge he

theorem split_small (h : Ultra v) (h2 : v 2 = 1) (ha : a ≠ 0) (hab : a^2 ≠ b^2)
    (hu : diagonalOrder v a b < |placeOrder v a|) :
    diagonalOrder v (a^2) (b^2) ≤ 2 * diagonalOrder v a b := by
  have he := h a b (-a) (fun he => hab (by rw [he])) (neg_ne h2 ha) (opposite hab.symm)
  have hh : diagonalOrder v b (-a) = diagonalOrder v a (-b) := by
    rw [diagonal_symm v b]
    simpa only [neg_neg] using diagonal_neg v a (-b)
  rw [hh,reflected h2 ha] at he
  rw [square_split v hab,two_mul]
  exact add_le_add_left (le_of_not_gt fun hh' => (lt_min hu hh').not_ge he) _

end Septic.Parameters
