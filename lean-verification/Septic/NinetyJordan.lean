import Septic.TripleGroup

/-! Записка 52. Транзитивная группа степени семь с порядком, кратным пяти, содержит A₇. -/
namespace Septic.Ninety
open Finset Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)} {d a b i j r : Label}

theorem full_of_five (ht : IsPretransitive H Label) (hd : 5 ∣ Nat.card H) : A7 ≤ H := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨p,hp⟩ := exists_prime_orderOf_dvd_card' 5 hd
  have ho : orderOf (p : Perm Label) = 5 := (Subgroup.orderOf_coe p).trans hp
  have hcyc : (p : Perm Label).IsCycle :=
    isCycle_of_prime_order' (by rw [ho]; decide) (by rw [ho]; decide)
  have hc : (p : Perm Label).support.card = 5 := hcyc.orderOf.symm.trans ho
  have hh : Nat.card Label = 7 := by simp [Label]
  have hprim : IsPreprimitive H Label := IsPreprimitive.of_prime_card (by rw [hh]; decide)
  haveI : IsMultiplyPreprimitive H Label 3 := by
    apply hprim.isMultiplyPreprimitive (n:=1) (s:=((p : Perm Label).support : Set Label)ᶜ)
    · apply Nat.add_left_cancel (n:=((p : Perm Label).support : Set Label).ncard)
      rw [Set.ncard_add_ncard_compl,Set.ncard_coe_finset,hc,hh]
    · rw [hh]; decide
    have := isPretransitive_of_isCycle_mem hcyc p.property
    apply IsPreprimitive.of_prime_card
    convert (by decide : Nat.Prime 5) using 1
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← hc]
    apply congr_arg
    ext x
    simp [SubMulAction.mem_ofFixingSubgroup_iff]
  exact alternating_of_triple H

end Septic.Ninety
