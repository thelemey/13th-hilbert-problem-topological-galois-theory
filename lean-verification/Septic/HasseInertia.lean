import Septic.HasseReduction
import Septic.TameOrbit

/-! Записка 55. §2. Ограничение локальной кратности порядком группы инерции в характеристике 17. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)

open Ninety MulAction
variable {D : IntermediateField k M}
variable [IsAlgClosed k] [CharP M 17]
include h

theorem order_bound [IsGalois D M] [FiniteDimensional D M]
    (hx : Transcendental k x) (he : k⟮x⟯ = D) (hw : w.val x < 1) :
    placeOrder w.val x ≤ (Nat.card (inertia D w) : ℤ) := by
  obtain ⟨S,hS,hd⟩ := divisor_degree h hx
  have hn : x ≠ 0 := fun hh => hx (hh.symm ▸ isAlgebraic_zero)
  have hm : x ∈ D := he ▸ mem_adjoin_simple_self k x
  have hh := orbit_sum hm hw hS hn
  rw [hd,he,← IsGalois.card_aut_eq_finrank,← orbit_card D w,Nat.cast_mul] at hh
  haveI : Finite (orbit (M ≃ₐ[D] M) w) := Finite.finite_mulAction_orbit w
  haveI : Nonempty (orbit (M ≃ₐ[D] M) w) := ⟨⟨w,mem_orbit_self _⟩⟩
  exact le_of_mul_le_mul_left hh (by exact_mod_cast Nat.card_pos)

include ht in
theorem finite_bound [IsGalois k⟮t⟯ M] (hv : Value w t a) :
    placeOrder w.val (t-algebraMap k M a) ≤ (Nat.card (inertia k⟮t⟯ w) : ℤ) := by
  haveI := finite_parameter h.fg h.trdeg ht
  have hu : w.val (algebraMap k M a-t) < 1 := by
    rw [← neg_sub,w.val.map_neg]
    exact value_iff.mp hv
  have hh := order_bound h (shift_transcendental ht a) (shift_parameter t a) (w:=w) hu
  rwa [placeOrder,← neg_sub,w.val.map_neg] at hh

end Septic.HasseWitt
