import Septic.SmallCycles
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.GroupAction.Jordan

/-! Записка 39, §1. Любая трижды транзитивная группа степени семь
содержит A₇. Используются теорема Коши, шесть слов и теорема Жордана
для 3-цикла. Классификация конечных простых групп не нужна. -/
namespace Septic
open Equiv Equiv.Perm MulAction

variable (H : Subgroup (Perm Label)) [IsMultiplyPretransitive H Label 3]

theorem triple_card : 210 ∣ Nat.card H := by
  let u : Triple := ⟨fun i => ⟨i.val,by omega⟩,by
    intro i j h
    exact Fin.ext (congrArg (fun x : Label => x.val) h)⟩
  have he := (stabilizer H u).index_dvd_card
  rw [index_stabilizer,orbit_eq_univ,Set.ncard_univ,Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin] at he
  exact he

omit [IsMultiplyPretransitive H Label 3] in
private theorem normalized_five (p : Perm Label) (ho : orderOf p = 5)
    (h₅ : p 5 = 5) (h₆ : p 6 = 6) :
    ∃ i j : ℕ, ((finRotate 7 ^ i * p ^ j) ^ 2).IsThreeCycle := by
  have hp : p.IsCycle := isCycle_of_prime_order' (by rw [ho]; decide) (by rw [ho]; decide)
  have he : ({5,6} : Finset Label) = p.supportᶜ := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl <;> simp [h₅,h₆]
    · rw [Finset.card_compl,← hp.orderOf,ho]
      decide
  have hm (i : Label) (hi : i ∉ ({5,6} : Finset Label)) : p i ≠ i := by
    rw [he,Finset.mem_compl,not_not,mem_support] at hi
    exact hi
  obtain ⟨n,hn⟩ := hp.exists_pow_eq (hm 0 (by decide)) (hm 1 (by decide))
  have hk : (p ^ n) ^ 5 = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,← ho,pow_orderOf_eq_one,one_pow]
  obtain ⟨i,j,h⟩ := three_word _ hn (pow_apply_eq_self_of_apply_eq_self h₅ n)
    (pow_apply_eq_self_of_apply_eq_self h₆ n) hk
  exact ⟨i,n*j,by rw [pow_mul]; exact h⟩

private theorem five_positions (e : Perm Label) :
    ∃ b ∈ H, orderOf (MulAut.conj e b) = 5 ∧
      MulAut.conj e b 5 = 5 ∧ MulAut.conj e b 6 = 6 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨p,hp⟩ := exists_prime_orderOf_dvd_card' 5
    (dvd_trans (by decide : 5 ∣ 210) (triple_card H))
  have ho : orderOf (p : Perm Label) = 5 := (Subgroup.orderOf_coe p).trans hp
  have hcyc : (p : Perm Label).IsCycle :=
    isCycle_of_prime_order' (by rw [ho]; decide) (by rw [ho]; decide)
  have hcard : 1 < (p : Perm Label).supportᶜ.card := by
    rw [Finset.card_compl,← hcyc.orderOf,ho]; decide
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_compl,mem_support,not_not] at hu hv
  have ht : IsMultiplyPretransitive H Label 2 :=
    isMultiplyPretransitive_of_le (n := 3) (by decide) (by simp [Label])
  obtain ⟨w,hw,hw'⟩ := is_two_pretransitive_iff.mp ht huv
    (e.symm.injective.ne (by decide : (5 : Label) ≠ 6))
  let b := w * p * w⁻¹
  have hfix (x y : Label) (hx : (p : Perm Label) x = x)
      (hy : w • x = e.symm y) : MulAut.conj e (b : Perm Label) y = y := by
    have hh : (w : Perm Label) x = e⁻¹ y := hy
    simp only [MulAut.conj_apply,b,Subgroup.coe_mul,Subgroup.coe_inv,Perm.mul_apply,
      ← hh,Perm.inv_apply_self,hx]
    rw [hh,Perm.apply_inv_self]
  refine ⟨b,b.property,?_,hfix u _ hu hw,hfix v _ hv hw'⟩
  rw [MulEquiv.orderOf_eq,Subgroup.orderOf_coe,show b = MulAut.conj w p from rfl,
    MulEquiv.orderOf_eq,hp]

theorem alternating_of_triple : A7 ≤ H := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 7
    (dvd_trans (by decide : 7 ∣ 210) (triple_card H))
  have ho : orderOf (g : Perm Label) = 7 := (Subgroup.orderOf_coe g).trans hg
  have hcyc : (g : Perm Label).IsCycle := isCycle_of_prime_order'' (by decide) ho
  have hr : (finRotate 7).IsCycle := isCycle_finRotate (n := 5)
  obtain ⟨e,he⟩ := isConj_iff.mp (hcyc.isConj hr (by
    rw [← hcyc.orderOf, ho, support_finRotate (n := 5)]; decide))
  obtain ⟨b,hb,hp,h₅,h₆⟩ := five_positions H e
  obtain ⟨i,j,h⟩ := normalized_five _ hp h₅ h₆
  have he' : MulAut.conj e (g : Perm Label) = finRotate 7 := he
  rw [← he',← map_pow,← map_pow,← map_mul,← map_pow] at h
  have ht : IsMultiplyPretransitive H Label 2 :=
    isMultiplyPretransitive_of_le (n := 3) (by decide) (by simp [Label])
  rw [MulAut.conj_apply,IsThreeCycle,cycleType_conj] at h
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    (isPreprimitive_of_is_two_pretransitive ht) h
    (H.pow_mem (H.mul_mem (H.pow_mem g.property i) (H.pow_mem hb j)) 2)

end Septic
