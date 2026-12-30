import Septic.PriceLinearKernel
import Septic.PriceLineOrder
import Septic.PriceCycleOrders

/-! Записка 58. §5. Проективный образ двумерной линейной серии с малым ядром. -/
namespace Septic.Price
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G] [Finite G]
    [CharZero k] [CharZero M] [IsAlgClosed k] {τ : G →* (M ≃ₐ[k] M)} {m : ℕ}
open Equiv

theorem twelve {J : Type} [Group J] {σ : J →* Perm Label} (hi : Function.Injective σ)
    (g : J) : orderOf g ≤ 12 := by
  have he := List.mem_toFinset.mpr (cycle_orders (a:=false) (σ g) (by simp))
  rw [order_lists.2.2.2.2,orderOf_injective σ hi] at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  omega

theorem image_order {J : Type} [Group J] (ψ : G →* J)
    (ho : ∀ g : G, orderOf g ≤ 12) (g : ψ.range) : orderOf g ≤ 12 := by
  obtain ⟨x,rfl⟩ := ψ.rangeRestrict_surjective g
  exact (Nat.le_of_dvd (orderOf_pos x) (orderOf_map_dvd ψ.rangeRestrict x)).trans (ho x)

theorem pencil_order {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {σ : G →* Perm Label} (hi : Function.Injective σ)
    (h : CurveField k M) (hg : gapGenus k M = 0)
    (f : G →* Module.End k V) (hd : finrank k V = 2)
    (hs : ∀ g, ∀ c : k, f g = c • (1 : Module.End k V) → τ g = 1)
    (hk : Nat.card τ.ker ≤ 2) : Nat.card τ.range ≤ 24 := by
  letI : Finite τ.range := Finite.of_surjective τ.rangeRestrict τ.rangeRestrict_surjective
  by_contra! hb
  have ho := twelve hi
  have hr := line_order h hg τ.range.subtype_injective (image_order τ ho) hb
  have he := τ.ker.index_mul_card
  rw [Subgroup.index_ker,hr] at he
  have hp : 0 < Nat.card τ.ker := Nat.card_pos
  rcases (show Nat.card τ.ker = 1 ∨ Nat.card τ.ker = 2 by omega) with h1|h2
  · haveI : Subsingleton τ.ker := (Nat.card_eq_one_iff_unique.mp h1).1
    have hu := (MonoidHom.ker_eq_bot_iff τ).mp (show τ.ker = ⊥ by
      apply le_bot_iff.mp
      exact fun x hx => Subgroup.mem_bot.mpr
        (congrArg (fun y : τ.ker => y.val) (Subsingleton.elim ⟨x,hx⟩ 1)))
    have hl := line_no_half h hg hu ho (by omega)
    obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' 2 (show 2 ∣ Nat.card G by omega)
    obtain ⟨c,hc⟩ := scalar_end hl ht f hd
    have ht' : t = 1 := hu ((hs t c hc).trans (map_one τ).symm)
    rw [ht',orderOf_one] at ht
    omega
  obtain ⟨e⟩ := double_kernel_product hi (by omega) τ.ker h2
  have hh := killed_five (ψ:=τ) e f hd (fun g hu => hs g 1 (by rw [hu,one_smul]))
  omega

end Septic.Price
