import Septic.PriceBundleHurwitz
import Septic.PriceGenusTables
import Septic.PriceCycleOrders

/-! Записка 58. §§8–9. Таблица из порядков перестановок применяется к фактическому действию на кривой. -/
namespace Septic.Price
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G] [Finite G]
    [CharZero k] [CharZero M] [IsAlgClosed k] {τ : G →* (M ≃ₐ[k] M)} {m : ℕ}
open Equiv
variable {r n : ℕ} {a : Bool} {T : Table}

theorem Table.from_action (hv : T.check = true)
    (h : CurveField k M) (hi : Function.Injective τ)
    (hs : Nat.card G = T.size) (ho : ∀ g : G, orderOf g ≤ 12)
    (hn : ∀ g : G, g ≠ 1 → orderOf g ∈ T.orders)
    (hb : Bundle τ m) (hp : 0 < m) (hl : m < T.limit)
    (hu : 30*m < Nat.card G) (hr : T.dim ≤ r) :
    castelFormula m r < 2 * gapGenus k M := by
  obtain ⟨g₀,es,hf,he,hd⟩ := action_signature h hi
  have hg := hb.genus_ge_two h hi ho hp hu
  have hx := hd m hb
  rw [hs] at hf hx
  by_contra! hc
  refine Table.exclude hv hp hl hr hg ?_ hx hf hc
  intro i hm
  obtain ⟨hh,g,rfl⟩ := he i hm
  exact hn g (by intro ht;rw [ht,orderOf_one] at hh;omega)

omit [Finite G] in
theorem orders_from_embedding {σ : G →* Perm (Fin n)} (hi : Function.Injective σ)
    (he : a = true → ∀ g, Perm.sign (σ g) = 1)
    (ht : (orders n a).toFinset = insert 1 T.orders.toFinset)
    (g : G) (hg : g ≠ 1) : orderOf g ∈ T.orders := by
  rw [← orderOf_injective σ hi]
  exact order_in ht (fun h => he h g) (fun h => hg (hi (h.trans (map_one σ).symm)))

omit [Finite G] in
theorem orders_bound (hn : ∀ g : G, g ≠ 1 → orderOf g ∈ T.orders)
    (ht : ∀ i ∈ T.orders, i ≤ 12) (g : G) : orderOf g ≤ 12 := by
  by_cases hg : g = 1
  · rw [hg,orderOf_one];decide
  exact ht _ (hn _ hg)

end Septic.Price
