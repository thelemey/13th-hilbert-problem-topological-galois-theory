import Septic.ThresholdScore

/-! Записка 53. Веса инерций порядков от двух до пяти. Достаточно теоремы Коши для порядка четыре. -/
namespace Septic.Threshold
open Finset MulAction Equiv Equiv.Perm
open scoped Classical

variable {I : Subgroup A7} {g : A7}

theorem moves_card {G : Type} [Group G] [Fintype G] (I : Subgroup G) : (moves I).card = Nat.card I - 1 := by
  have hh : Nat.card I = (univ.filter (fun g => g ∈ I)).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold moves
  rw [card_erase_of_mem (by simp),hh]

theorem moves_order (hg : g ∈ moves I) : orderOf g ≠ 1 ∧ orderOf g ∣ Nat.card I := by
  obtain ⟨hn,hi⟩ := mem_moves.mp hg
  refine ⟨mt orderOf_eq_one_iff.mp hn,?_⟩
  let p : I := ⟨g,hi⟩
  exact (Subgroup.orderOf_coe p).symm ▸ orderOf_dvd_natCard p

theorem weight_prime {p : ℕ} (hp : Nat.Prime p) (hc : Nat.card I = p)
    {b : ℤ} (hb : ∀ {g : A7}, orderOf g = p → b ≤ score g) :
    ((p-1:ℕ):ℤ) * b ≤ weight I := by
  rw [← hc,← moves_card,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro g hg
  obtain ⟨hn,hd⟩ := moves_order hg
  rw [hc] at hd
  exact hb ((hp.eq_one_or_self_of_dvd _ hd).resolve_left hn)

theorem weight_four (hc : Nat.card I = 4) : 250 ≤ weight I := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 2 (show 2 ∣ Nat.card I by rw [hc];decide)
  have ho : orderOf g.val = 2 := (Subgroup.orderOf_coe g).trans hg
  have hm : g.val ∈ moves I := mem_moves.mpr ⟨fun he => by
    rw [he,orderOf_one] at ho
    contradiction,g.property⟩
  have he : (∑ _ ∈ (moves I).erase g.val, (50:ℤ)) ≤ ∑ t ∈ (moves I).erase g.val, score t := by
    apply sum_le_sum
    intro t ht
    obtain ⟨hn,hd⟩ := moves_order (mem_erase.mp ht).2
    rw [hc] at hd
    have hu := Nat.le_of_dvd (by decide : 0 < 4) hd
    have hl := orderOf_pos t
    have hh : orderOf t = 2 ∨ orderOf t = 4 := by
      interval_cases orderOf t <;> first | contradiction | decide
    exact hh.elim (fun h => le_trans (by decide) (score_two h)) score_four
  rw [sum_const,card_erase_of_mem hm,moves_card,hc,nsmul_eq_mul] at he
  rw [weight,← add_sum_erase _ _ hm]
  have hh := score_two ho
  omega

end Septic.Threshold
