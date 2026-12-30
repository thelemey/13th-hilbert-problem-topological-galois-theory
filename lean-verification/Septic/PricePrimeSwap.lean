import Septic.PriceCosetFixed
import Septic.NinetyJordan

/-! Записка 58. §6. Нечётный индекс в простой степени и исключение порядка 336. -/
namespace Septic.Price
open Equiv Equiv.Perm
open scoped Classical

theorem odd_index_top {α : Type*} [Fintype α] [DecidableEq α] {H : Subgroup (Perm α)}
    (hp : (Fintype.card α).Prime) (hd : Fintype.card α ∣ Nat.card H)
    (hi : ¬ 2 ∣ H.index) : H = ⊤ := by
  haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp hp.one_lt
  obtain ⟨a,b,hab⟩ := exists_pair_ne α
  have hs : IsSwap (swap a b) := ⟨a,b,hab,rfl⟩
  obtain ⟨g,hg⟩ := conjugate_in_subgroup H hs.orderOf hi
  exact subgroup_eq_top_of_swap_mem hp (by simpa only [Nat.card_eq_fintype_card] using hd) hg
    (by rw [isSwap_iff_cycleType,cycleType_conj];exact isSwap_iff_cycleType.mp hs)

theorem index_seven (H : Subgroup (Perm Label)) : H.index * Nat.card H = 5040 := by
  rw [Subgroup.index_mul_card,Nat.card_perm,Nat.card_fin]
  decide

theorem no_order_336 (H : Subgroup (Perm Label)) : Nat.card H ≠ 336 := by
  intro hc
  have he := index_seven H
  rw [hc] at he
  have ht := odd_index_top (H:=H) (by decide) (by rw [hc];decide) (by omega)
  rw [Subgroup.index_eq_one.mpr ht] at he
  omega

end Septic.Price
