import Septic.TameOrbit
import Septic.TameOrder
import Septic.FiniteLayer

/-! Записка 52. Равенство индекса ветвления порядку циклической инерции. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
open MulAction
variable {D : IntermediateField k M} {π : M}

variable [IsAlgClosed k] [CharZero k] [CharZero M] (h : CurveField k M)
include h

theorem index [IsGalois D M] (hx : Transcendental k x) (he : k⟮x⟯ = D)
    (hw : w.val x < 1) :
    placeOrder w.val x = (Nat.card (inertia D w) : ℤ) := by
  haveI : FiniteDimensional D M := by rw [← he]; exact finite_parameter h.fg h.trdeg hx
  have hn : x ≠ 0 := fun hh => hx (hh.symm ▸ isAlgebraic_zero)
  have hp := (order_pos _ hn).mpr hw
  have hh := inertia_dvd (w:=w) h hn (show x ∈ D from he ▸ mem_adjoin_simple_self k x)
    (Int.toNat_of_nonneg hp.le).symm
  have hl := Nat.le_of_dvd (show 0 < (placeOrder w.val x).toNat by omega) hh
  exact le_antisymm (order_le_inertia hx he hw) (by omega)

variable [IsGalois k⟮s⟯ M] (hs : Transcendental k s)
include hs

theorem finite_index (hw : Value w s a) :
    placeOrder w.val (algebraMap k M a - s) = (Nat.card (inertia k⟮s⟯ w) : ℤ) := by
  apply index h (shift_transcendental hs a) (shift_parameter s a)
  rw [← neg_sub,w.val.map_neg]
  exact value_iff.mp hw

theorem infinite_index (hw : 1 < w.val s) :
    -placeOrder w.val s = (Nat.card (inertia k⟮s⟯ w) : ℤ) := by
  rw [← inv_order]
  apply index h (inverse_transcendental hs) (inverse_parameter k s)
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ hw

end Septic.Ninety
