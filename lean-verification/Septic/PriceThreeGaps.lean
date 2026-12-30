import Septic.PriceTableAction

/-! Записка 58. §§8–9. Строгие неравенства для рода без дополнительных предположений о сигнатуре. -/
namespace Septic.Price
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G] [Finite G]
    [CharZero k] [CharZero M] [IsAlgClosed k] {τ : G →* (M ≃ₐ[k] M)} {m : ℕ}
open Equiv
variable {r n : ℕ} {a : Bool} {T : Table}

theorem s6_genus (e : G ≃* Perm (Fin 6)) (h : CurveField k M)
    (hi : Function.Injective τ) (hb : Bundle τ m) (hp : 0 < m)
    (hl : m < 24) (hr : 4 ≤ r) : castelFormula m r < 2 * gapGenus k M := by
  have hs : Nat.card G = 720 := by
    rw [Nat.card_congr e.toEquiv,Nat.card_perm,Nat.card_fin]
    decide
  let σ := e.toMonoidHom
  have hu : Function.Injective σ := e.injective
  have he : false = true → ∀ g, Perm.sign (σ g) = 1 := by simp
  have ht : (orders 6 false).toFinset = insert 1 s6.orders.toFinset := by
    rw [order_lists.2.2.1];decide
  have hn := orders_from_embedding (T:=s6) (a:=false) hu he ht
  have ho := orders_bound (T:=s6) hn (by decide)
  exact Table.from_action s6_valid h hi hs ho hn hb hp hl (by omega) hr

theorem a7_genus (e : G ≃* A7) (h : CurveField k M)
    (hi : Function.Injective τ) (hb : Bundle τ m) (hp : 0 < m)
    (hl : m < 60) (hr : 9 ≤ r) : castelFormula m r < 2 * gapGenus k M := by
  have hs : Nat.card G = 2520 := by
    rw [Nat.card_congr e.toEquiv,A7,nat_card_alternatingGroup,Nat.card_fin]
    decide
  let σ := A7.subtype.comp e.toMonoidHom
  have hu : Function.Injective σ := A7.subtype_injective.comp e.injective
  have he (_ : true = true) (g : G) : Perm.sign (σ g) = 1 := (e g).property
  have ht : (orders 7 true).toFinset = insert 1 a7.orders.toFinset := by
    rw [order_lists.2.2.2.1];decide
  have hn := orders_from_embedding (T:=a7) (a:=true) hu he ht
  have ho := orders_bound (T:=a7) hn (by decide)
  exact Table.from_action a7_valid h hi hs ho hn hb hp hl (by omega) hr

theorem s7_genus (e : G ≃* Perm Label) (h : CurveField k M)
    (hi : Function.Injective τ) (hb : Bundle τ m) (hp : 0 < m)
    (hl : m < 120) (hr : 13 ≤ r) : castelFormula m r < 2 * gapGenus k M := by
  have hs : Nat.card G = 5040 := by
    rw [Nat.card_congr e.toEquiv,Nat.card_perm,Nat.card_fin]
    decide
  let σ := e.toMonoidHom
  have hu : Function.Injective σ := e.injective
  have he : false = true → ∀ g, Perm.sign (σ g) = 1 := by simp
  have ht : (orders 7 false).toFinset = insert 1 s7.orders.toFinset := by
    rw [order_lists.2.2.2.2];decide
  have hn := orders_from_embedding (T:=s7) (a:=false) hu he ht
  have ho := orders_bound (T:=s7) hn (by decide)
  exact Table.from_action s7_valid h hi hs ho hn hb hp hl (by omega) hr

end Septic.Price
