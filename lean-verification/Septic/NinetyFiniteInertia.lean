import Septic.NinetyLocal
import Septic.NinetyFiber
import Septic.NinetyPeriods

/-! Записка 52. В конечном слое длины циклов равны кратностям специализированных корней. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable [IsAlgClosed k] [CharZero k] [CharZero M] {u : Label → k} (m : Model l s z)

include m

theorem Model.finite_cycle (hs : Value w s a) (hu : ∀ i, Value w (z i) (u i))
    (he : sevenPolynomial u = poly l a) (i : Label) :
    CycleBound k⟮s⟯ w (z i) ((poly l a).rootMultiplicity (u i)) := by
  let c := algebraMap k M (u i)
  have hn : z i - c ≠ 0 := sub_ne_zero.mpr fun hh =>
    m.moving i (hh.symm ▸ isAlgebraic_algebraMap (A:=M) (u i))
  haveI := m.properties.2.1
  refine ⟨z i-c,hn,(order_pos _ hn).mpr (value_iff.mp (hu i)),?_,?_,?_⟩
  · rw [← finite_index m.properties.1 m.trans hs]
    exact local_order (hu i) (m.moving i) (root m.eqn i) a
  · intro σ hσ
    have hc : σ c = c := σ.commutes (⟨c,k⟮s⟯.algebraMap_mem (u i)⟩ : k⟮s⟯)
    rwa [map_sub,hc,sub_left_inj] at hσ
  let T := univ.filter fun j => u j = u i
  refine ⟨T.image fun j => z j - c,?_,?_⟩
  · apply card_image_le.trans
    unfold T
    rw [fiber_card,he]
  intro g
  obtain ⟨p,_,hp⟩ := permuting m.eqn m.inj g.val
  have hc : g.val c = c := g.val.commutes (⟨c,k⟮s⟯.algebraMap_mem (u i)⟩ : k⟮s⟯)
  have hh := same_value g (hu i)
  rw [hp] at hh
  exact mem_image.mpr ⟨p i,mem_filter.mpr ⟨mem_univ _,unique (hu _) hh⟩,
    by rw [map_sub,hp,hc]⟩

theorem Model.branch_index {r : ℕ} (hs : Value w s a)
    (hd : ∀ b, f l b = a → (poly l a).rootMultiplicity b ∣ r)
    (hr : ∃ b, f l b = a ∧ (poly l a).rootMultiplicity b = r) :
    Nat.card (inertia k⟮s⟯ w) = r := by
  obtain ⟨u,hu,he⟩ := m.reduction hs
  obtain ⟨b,hb,hb'⟩ := hr
  obtain ⟨i,rfl⟩ := hits he hb
  exact m.index_by_cycles _ (m.finite_cycle hs hu he) (fun j => hd _ (in_fiber he j)) ⟨i,hb'⟩

end Septic.Ninety
