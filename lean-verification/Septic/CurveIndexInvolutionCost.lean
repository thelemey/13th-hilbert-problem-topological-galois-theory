import Septic.CurveIndexManySwaps
import Septic.CurveIndexInvolutions
import Septic.CurveIndexNegativeZero

/-! Записка 04. §6. Двойной подсчёт для 18 инволюций на пространстве сечений. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {τ : A7 →* (D ≃ₐ[k] D)} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
    [IsAlgClosed k] [CharZero k] [CharZero D] [FiniteDimensional F D]

theorem involution_cost (h : CurveField k D)
    (π : A7 ≃* (D ≃ₐ[F] D)) (hπ : ∀ g y, π g y = τ g y)
    (hf : Preserved τ f) (hd : Degree k f m)
    (hz : z ≠ 0) (hs : z ∈ divisorSpace k f)
    (u : PairIndex → A7) (hi : Function.Injective u)
    (hu : ∀ p, orderOf (u p) = 2 ∧ τ (u p) z = -z)
    (t : inertia F w) (ho : orderOf t = 2) (he : f w.val % 2 = 0) :
    432 ≤ Nat.card (inertia F w) * m := by
  obtain ⟨T,ht,ht'⟩ := zeros_degree h hd hz hs
  have hh : orderOf (π.symm t.val) = 2 := by
    rw [MulEquiv.orderOf_eq,Subgroup.orderOf_coe,ho]
  have hc : Fintype.card PairIndex * (24 * 1) = 432 := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rw [← hc]
  refine le_trans (conjugate_sum hi (fun p => at_least_24 hh (hu p).1)
    (fun g => zeros f (τ g z) w) ?_) (zeros_sum π hπ hf w ht ht')
  intro p g hg
  have hn := (map_ne_zero_iff (τ g) (τ g).injective).mpr hz
  exact negative_zero h t ho hn (hf.stable g hs) (signed_translate π hπ t hg (hu p).2) he

end Septic.CurveIndex
