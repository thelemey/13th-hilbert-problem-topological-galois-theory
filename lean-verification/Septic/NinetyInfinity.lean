import Septic.NinetyFiber
import Septic.NinetyPeriods
import Septic.TameIndex

/-! Записка 52. Порядок инерции и порядок полюса параметра над бесконечностью. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable [IsAlgClosed k] [CharZero k] [CharZero M] {u : Label → k} (m : Model l s z)

include m

theorem Model.infinity_cycle (hs : 1 < w.val s) (i : Label) :
    CycleBound k⟮s⟯ w (z i) 7 := by
  have hn : z i ≠ 0 := fun he => m.moving i (he.symm ▸ isAlgebraic_zero)
  have ho := order_of_pole _ (m.at_infinity hs i)
  haveI := m.properties.2.1
  refine ⟨(z i)⁻¹,inv_ne_zero hn,by rw [inv_order]; omega,?_,?_,?_⟩
  · rw [← infinite_index m.properties.1 m.trans hs,inv_order]
    have he : placeOrder w.val s = placeOrder w.val (z i ^ 7) := by
      unfold placeOrder
      rw [← root m.eqn i,val_pole w.property (m.at_infinity hs i)]
    rw [he,order_power]
    ring
  · intro σ hσ
    rwa [map_inv₀,inv_inj] at hσ
  refine ⟨univ.image fun j => (z j)⁻¹,card_image_le.trans (by simp [Label]),?_⟩
  intro g
  obtain ⟨p,_,hp⟩ := permuting m.eqn m.inj g.val
  exact mem_image.mpr ⟨p i,mem_univ _,by rw [map_inv₀,hp]⟩

theorem Model.index_seven (hs : 1 < w.val s) : Nat.card (inertia k⟮s⟯ w) = 7 :=
  m.index_by_cycles (fun _ => 7) (m.infinity_cycle hs) (fun _ => dvd_refl _) ⟨0,rfl⟩

theorem Model.order_seven (hs : 1 < w.val s) : placeOrder w.val s = -7 := by
  haveI := m.properties.2.1
  have hh := infinite_index m.properties.1 m.trans hs
  rw [m.index_seven hs] at hh
  omega

end Septic.Ninety
