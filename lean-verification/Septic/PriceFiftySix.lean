import Septic.PricePrimeElements
import Septic.PriceSevenResidue

/-! Записка 58. §6. Исключение порядка 56 подсчётом элементов порядка семь. -/
namespace Septic.Price
open Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)}

theorem many_sevens (hc : Nat.card H = 56) : 48 ≤ Nat.card {g : H // orderOf g = 7} := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp (P : Sylow 7 H) : Nat.card (P : Subgroup H) = 7 := by
    have h7 : 7 ∣ Nat.card (P : Subgroup H) := P.dvd_card_of_dvd_card (by rw [hc];decide)
    have hd := (P : Subgroup H).card_subgroup_dvd_card
    obtain ⟨n,hn⟩ := P.isPGroup'.exists_card_eq
    rw [hn] at h7 ⊢
    rw [hn,hc] at hd
    by_cases h : 2 ≤ n
    · exact False.elim ((by decide : ¬7^2 ∣ 56) ((pow_dvd_pow 7 h).trans hd))
    have hh : n = 0 ∨ n = 1 := by omega
    rcases hh with rfl|rfl
    · exact False.elim ((by decide : ¬7 ∣ 7^0) h7)
    · exact pow_one _
  let P : Sylow 7 H := Classical.arbitrary _
  have hn := (normalizer_mod_seven (hp P)).1
  have hi := (P : Subgroup H).normalizer.index_mul_card
  rw [hn,hc] at hi
  have hm := many_prime_elements hp
  rw [P.card_eq_index_normalizer] at hm
  change (P : Subgroup H).normalizer.index * 7 = 56 at hi
  omega

theorem no_order_56 (H : Subgroup (Perm Label)) : Nat.card H ≠ 56 := by
  intro hc
  have ht := transitive_of_seven (H:=H) (by rw [hc];decide)
  have he := many_sevens hc
  let T := {g : H // orderOf g ≠ 7}
  have hl : Nat.card T ≤ 8 := by
    change Nat.card {g : H // ¬ orderOf g = 7} ≤ 8
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun g : H => orderOf g = 7),
      ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,hc]
    omega
  obtain ⟨t,ht'⟩ := exists_prime_orderOf_dvd_card' 2 (show 2 ∣ Nat.card H by rw [hc]; decide)
  have heq : t = 1 := by
    apply Subtype.ext
    apply Perm.ext
    intro a
    let K := stabilizer H a
    have hk : Nat.card K = 8 := by
      have hh := (stabilizer H a).index_mul_card
      rw [index_stabilizer,orbit_eq_univ,Set.ncard_univ,Nat.card_fin,hc] at hh
      unfold K
      omega
    let f : K → T := fun x => ⟨x.val,by
      have hd := K.orderOf_dvd_natCard x.property
      rw [hk] at hd
      intro hx
      rw [hx] at hd
      exact (by decide : ¬7 ∣ 8) hd⟩
    have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun u : T => u.val) h)
    have hcard := Nat.card_le_card_of_injective f hi
    have hf : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hi,by rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card];omega⟩).2
    obtain ⟨x,hx⟩ := hf ⟨t,by omega⟩
    have hx' : x.val = t := congrArg Subtype.val hx
    exact show t • a = a from (mem_stabilizer_iff.mp
      (show t ∈ stabilizer H a from hx' ▸ x.property))
  rw [heq,orderOf_one] at ht'
  omega

end Septic.Price
