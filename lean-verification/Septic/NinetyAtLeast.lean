import Septic.NinetySections

/-! Записка 52. Фильтрация порядком, включая нулевую функцию. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {m n e : ℤ} {π : M} {ι : Type} [Fintype ι]

def AtLeast (w : Place k M) (n : ℤ) (x : M) : Prop := w.val x ≤ WithZero.exp (-n)

theorem atLeast_iff (hx : x ≠ 0) : AtLeast w n x ↔ n ≤ placeOrder w.val x := by
  rw [AtLeast,val_bound hx]; omega

namespace AtLeast

theorem zero (w : Place k M) (n : ℤ) : AtLeast w n 0 := by
  rw [AtLeast,map_zero]; exact WithZero.zero_le _

theorem weaken (hx : AtLeast w n x) (h : m ≤ n) : AtLeast w m x :=
  le_trans hx (WithZero.exp_le_exp.mpr (neg_le_neg h))

theorem exact_order (w : Place k M) (x : M) : AtLeast w (placeOrder w.val x) x := by
  by_cases hn : x = 0
  · rw [hn]; exact zero _ _
  exact (atLeast_iff hn).mpr le_rfl

theorem mul (hx : AtLeast w n x) (hy : AtLeast w m y) : AtLeast w (n+m) (x*y) := by
  rw [AtLeast,map_mul,neg_add,WithZero.exp_add]
  exact mul_le_mul' hx hy

theorem mul_const (hx : AtLeast w n x) (c : k) : AtLeast w n (algebraMap k M c*x) := by
  rw [AtLeast,map_mul]
  exact (mul_le_of_le_one_left (WithZero.zero_le _) (w.property.2 c)).trans hx

theorem sum {J : Type} {f : J → M} (T : Finset J) (hh : ∀ i ∈ T, AtLeast w n (f i)) :
    AtLeast w n (∑ i ∈ T, f i) := by
  apply w.val.map_sum_le
  exact hh

theorem regular : AtLeast w 0 x ↔ w.val x ≤ 1 := by simp [AtLeast]

theorem scale (ho : placeOrder w.val π = 1) (hx : AtLeast w n x) :
    w.val (π^(-n)*x) ≤ 1 := by
  apply regular.mp
  have hh := (exact_order w (π^(-n))).mul hx
  rwa [order_zpow,ho,mul_one,neg_add_cancel] at hh

theorem raise (hn : π ≠ 0) (ho : placeOrder w.val π = 1)
    (hx : Value w (π^(-n)*x) 0) : AtLeast w (n+1) x := by
  by_cases ht : x = 0
  · rw [ht]; exact zero _ _
  rw [value_iff,map_zero,sub_zero] at hx
  have hh := (order_pos _ (mul_ne_zero (zpow_ne_zero _ hn) ht)).mpr hx
  rw [order_mul _ (zpow_ne_zero _ hn) ht,order_zpow,ho] at hh
  rw [atLeast_iff ht]; omega

end AtLeast

end Septic.Ninety
