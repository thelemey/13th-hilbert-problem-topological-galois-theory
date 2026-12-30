import Septic.PriceSevenResidue
import Septic.PriceSevenIndex

/-! Записка 58. §6. Чётная часть и все транзитивные группы порядка больше 120. -/
namespace Septic.Price
open Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)}

theorem even_half {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {J : Subgroup (Perm α)} (hn : ¬ J ≤ alternatingGroup α) :
    2 * Nat.card (alternatingGroup α ⊓ J : Subgroup (Perm α)) = Nat.card J := by
  let A := alternatingGroup α
  have hd : A.relIndex J ∣ 2 :=
    (Subgroup.relIndex_dvd_index_of_normal A J).trans
      (dvd_of_eq alternatingGroup.index_eq_two)
  have he : A.relIndex J = 2 := (Nat.dvd_prime Nat.prime_two |>.mp hd).resolve_left
    (fun h => hn (Subgroup.relIndex_eq_one.mp h))
  have hc := (A.subgroupOf J).index_mul_card
  change A.relIndex J * _ = _ at hc
  rw [he,← Subgroup.inf_subgroupOf_right A J,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (show A ⊓ J ≤ J from inf_le_right)).toEquiv] at hc
  exact hc

theorem order_168_even (hc : Nat.card H = 168) : H ≤ A7 := by
  by_contra hn
  have he := even_half hn
  change 2 * Nat.card (A7 ⊓ H : Subgroup (Perm Label)) = Nat.card H at he
  exact no_order_84 (A7 ⊓ H) (by omega)

theorem over_alternating {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {J : Subgroup (Perm α)} (ha : alternatingGroup α ≤ J) :
    J = ⊤ ∨ J = alternatingGroup α := by
  have hd := Subgroup.index_dvd_of_le ha
  rw [alternatingGroup.index_eq_two] at hd
  exact ((Nat.dvd_prime Nat.prime_two).mp hd).imp Subgroup.index_eq_one.mp
    eq_alternatingGroup_of_index_eq_two

theorem transitive_cases (ht : IsPretransitive H Label) (hb : 120 < Nat.card H) :
    H = ⊤ ∨ H = A7 ∨ (Nat.card H = 168 ∧ H ≤ A7) := by
  by_cases ha : A7 ≤ H
  · exact (over_alternating ha).imp_right Or.inl
  have he := transitive_large ht ha hb
  exact Or.inr (Or.inr ⟨he,order_168_even he⟩)

end Septic.Price
