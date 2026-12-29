import Septic.TamePlaces

/-! Записка 52. Автоморфизм конечного порядка с тождественным действием на старших членах тривиален. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
open MulAction
variable {D : IntermediateField k M} {π : M}

theorem iterate_difference (g : inertia D w)
    (ht : ∀ y : M, y ≠ 0 → Value w (g.val y / y) 1) (hx : g.val x ≠ x) (n : ℕ) :
    Value w (((g.val^n) x - x) / (g.val x - x)) (n : k) := by
  have hn := sub_ne_zero.mpr hx
  induction n with
  | zero =>
    change Value w ((x-x)/(g.val x-x)) ((0:ℕ) : k)
    rw [sub_self,zero_div,Nat.cast_zero]
    exact vzero w
  | succ n ih =>
    have hu := vadd (vmul (same_value g ih) (ht _ hn)) (vone w)
    rw [mul_one,map_div₀,map_sub,map_sub] at hu
    have hg : g.val (g.val x)-g.val x ≠ 0 := sub_ne_zero.mpr (g.val.injective.ne hx)
    rw [pow_succ',Nat.cast_succ]
    change Value w ((g.val ((g.val^n) x)-x)/(g.val x-x)) _
    convert hu using 1
    field_simp
    ring

theorem trivial [CharZero k] [Finite (inertia D w)] (g : inertia D w)
    (ht : ∀ y : M, y ≠ 0 → Value w (g.val y / y) 1) : g = 1 := by
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  change g.val x = x
  by_contra hx
  have hh := iterate_difference g ht hx (orderOf g)
  have he : g.val ^ orderOf g = 1 := by rw [← Subgroup.coe_pow,pow_orderOf_eq_one]; rfl
  rw [he,AlgEquiv.one_apply,sub_self,zero_div] at hh
  exact (Nat.cast_ne_zero.mpr (orderOf_pos g).ne') (unique hh (vzero w))

end Septic.Ninety
