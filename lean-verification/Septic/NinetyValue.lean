import Septic.NinetyPole
import Septic.PlaceValue

/-! Записка 52. Значения сумм и произведений в точке кривой. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}

theorem unique (hx : Value w x a) (hy : Value w x b) : a = b :=
  (constResidue w).injective (Reduces.unique hx hy)

theorem vzero (w : Place k M) : Value w 0 0 := by
  rw [Value,map_zero]
  exact Reduces.zero _

theorem vone (w : Place k M) : Value w 1 1 := by
  rw [Value,map_one]
  exact Reduces.one _

theorem vadd (hx : Value w x a) (hy : Value w y b) : Value w (x+y) (a+b) := by
  rw [Value,map_add]
  exact Reduces.add hx hy

theorem vsub (hx : Value w x a) (hy : Value w y b) : Value w (x-y) (a-b) := by
  rw [Value,map_sub]
  exact Reduces.sub hx hy

theorem vmul (hx : Value w x a) (hy : Value w y b) : Value w (x*y) (a*b) := by
  rw [Value,map_mul]
  exact Reduces.mul hx hy

theorem vpow (hx : Value w x a) (n : ℕ) : Value w (x^n) (a^n) := by
  rw [Value,map_pow]
  exact Reduces.pow hx n

theorem vsum {ι : Type} (S : Finset ι) {x : ι → M} {a : ι → k}
    (h : ∀ i, Value w (x i) (a i)) : Value w (∑ i ∈ S, x i) (∑ i ∈ S, a i) := by
  rw [Value,map_sum]
  exact Reduces.sum _ h

theorem vprod {ι : Type} (S : Finset ι) {x : ι → M} {a : ι → k}
    (h : ∀ i, Value w (x i) (a i)) : Value w (∏ i ∈ S, x i) (∏ i ∈ S, a i) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact vone _
  | @insert i T hi ih => rw [prod_insert hi,prod_insert hi]; exact vmul (h i) ih

theorem vinv (hx : 1 < w.val x) : Value w x⁻¹ 0 := by
  rw [value_iff,map_zero,sub_zero,map_inv₀]
  exact inv_lt_one_of_one_lt₀ hx

theorem at_pole (hx : 1 < w.val x) (l : k) :
    Value w (f (algebraMap k M l) x / x^7) 1 := by
  have hn : x ≠ 0 := by rintro rfl; simp at hx
  have hu := vinv hx
  have ht := vmul (vpow (vsub (vone w) hu) 2)
    (vsub (vone w) (vmul (value_const w l) hu))
  simp only [mul_zero,sub_zero,one_pow,mul_one] at ht
  convert ht using 1
  unfold f
  field_simp

end Septic.Ninety
