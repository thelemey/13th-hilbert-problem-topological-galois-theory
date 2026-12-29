import Septic.TameCharacter

/-! Записка 52. Порядок элемента инерции делит порядок нуля любой неподвижной функции. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
open MulAction
variable {D : IntermediateField k M} {π : M}

variable [IsAlgClosed k] [CharZero k] [Finite (inertia D w)] (h : CurveField k M)
include h

theorem fixes_power (g : inertia D w) (hx : x ≠ 0) {n : ℕ} (hn : placeOrder w.val x = n)
    {r : ℕ} (he : (g.val^r) x = x) : orderOf g ∣ r*n := by
  obtain ⟨χ,hi,hχ⟩ := tame h D w
  have hh := hχ (g^r) x hx
  rw [Subgroup.coe_pow,he,div_self hx,hn,zpow_natCast,map_pow,← pow_mul] at hh
  rw [← orderOf_injective χ hi,orderOf_dvd_iff_pow_eq_one]
  exact unique hh (vone w)

theorem generator : ∃ g : inertia D w, orderOf g = Nat.card (inertia D w) := by
  haveI := cyclic h D w
  exact IsCyclic.exists_ofOrder_eq_natCard

theorem inertia_dvd (hx : x ≠ 0) (hm : x ∈ D) {n : ℕ} (hn : placeOrder w.val x = n) :
    Nat.card (inertia D w) ∣ n := by
  obtain ⟨g,hg⟩ := generator (D:=D) (w:=w) h
  have he : (g.val^1) x = x := by rw [pow_one]; exact g.val.commutes (⟨x,hm⟩ : D)
  simpa only [hg,one_mul] using fixes_power h g hx hn he

end Septic.Ninety
