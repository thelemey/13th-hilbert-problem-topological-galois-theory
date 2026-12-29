import Septic.TameKernel
import Septic.TameRatio

/-! Записка 52. Точный характер инерции и его действие на всех ненулевых функциях. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
open MulAction
variable {D : IntermediateField k M} {π : M}

variable [IsAlgClosed k] (h : CurveField k M) (D : IntermediateField k M) (w : Place k M)
include h

theorem character_exists :
    ∃ χ : inertia D w →* k, ∀ g : inertia D w, χ g ≠ 0 ∧
      ∀ x : M, x ≠ 0 → Value w (g.val x / x) (χ g ^ placeOrder w.val x) := by
  obtain ⟨t,hn,ho⟩ := uniformizer_order w.property.1
  have hh (g : inertia D w) : w.val (g.val t / t) = 1 := by
    rw [map_div₀,invariant,div_self (val_ne_zero _ hn)]
  choose u hu hv using fun g => unit_value h (hh g)
  let χ : inertia D w →* k := {
    toFun := u
    map_one' := by
      have hh := hu 1
      change Value w (t/t) _ at hh
      rw [div_self hn] at hh
      exact unique hh (vone w)
    map_mul' := by
      intro g p
      have hh := vmul (same_value g (hu p)) (hu g)
      rw [map_div₀,div_mul_div_cancel₀ ((map_ne_zero g.val).mpr hn),mul_comm (u p)] at hh
      exact unique (hu (g*p)) hh }
  exact ⟨χ,fun g => ⟨hv g,fun _ hx => leading_ratio h g hn ho (hu g) (hv g) hx⟩⟩

theorem tame [CharZero k] [Finite (inertia D w)] :
    ∃ χ : inertia D w →* k, Function.Injective χ ∧ ∀ g : inertia D w,
      ∀ x : M, x ≠ 0 → Value w (g.val x / x) (χ g ^ placeOrder w.val x) := by
  obtain ⟨χ,hχ⟩ := character_exists h D w
  refine ⟨χ,(injective_iff_map_eq_one χ).mpr ?_,fun g => (hχ g).2⟩
  intro g hg
  apply trivial
  intro x hx
  simpa only [hg,one_zpow] using (hχ g).2 x hx

theorem cyclic [CharZero k] [Finite (inertia D w)] : IsCyclic (inertia D w) := by
  obtain ⟨χ,hi,_⟩ := tame h D w
  exact isCyclic_of_subgroup_isDomain χ hi

end Septic.Ninety
