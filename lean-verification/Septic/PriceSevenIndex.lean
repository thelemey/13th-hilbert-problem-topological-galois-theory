import Septic.PricePrimeSwap

/-! Записка 58. §6. Индекс транзитивной группы, не содержащей A₇. -/
namespace Septic.Price
open Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)}

theorem seven_dvd (ht : IsPretransitive H Label) : 7 ∣ Nat.card H := by
  have he := (stabilizer H (0 : Label)).index_dvd_card
  rw [index_stabilizer,orbit_eq_univ,Set.ncard_univ,Nat.card_fin] at he
  exact he

theorem three_not_dvd_full (ht : IsPretransitive H Label)
    (hi : ¬ 3 ∣ H.index) : A7 ≤ H := by
  have hs : IsThreeCycle (swap (0 : Label) 1 * swap 0 2) :=
    isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  obtain ⟨g,hg⟩ := conjugate_in_subgroup H hs.orderOf hi
  have hp : IsPreprimitive H Label := IsPreprimitive.of_prime_card (by rw [Nat.card_fin];decide)
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hp
    (by rw [IsThreeCycle,cycleType_conj];exact hs.cycleType) hg

theorem seven_index (ht : IsPretransitive H Label) (ha : ¬ A7 ≤ H) : 30 ∣ H.index := by
  have h2 : 2 ∣ H.index := by
    by_contra hn
    have hh := odd_index_top (H:=H) (by decide) (by simpa using seven_dvd ht) hn
    exact ha (hh.symm ▸ le_top)
  have h3 : 3 ∣ H.index := by
    by_contra hn
    exact ha (three_not_dvd_full ht hn)
  have h5 : 5 ∣ H.index := by
    by_contra hn
    have hc : 5 ∣ H.index * Nat.card H := by rw [index_seven];decide
    exact ha (Ninety.full_of_five ht ((show Nat.Prime 5 by decide).dvd_mul.mp hc |>.resolve_left hn))
  exact (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd
    ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3) h5

theorem transitive_order (ht : IsPretransitive H Label) (ha : ¬ A7 ≤ H) :
    Nat.card H ∣ 168 := by
  obtain ⟨k,hk⟩ := seven_index ht ha
  have he := index_seven H
  rw [hk,mul_assoc] at he
  exact ⟨k,by rw [mul_comm];omega⟩

theorem transitive_large (ht : IsPretransitive H Label) (ha : ¬ A7 ≤ H)
    (hb : 120 < Nat.card H) : Nat.card H = 168 := by
  have hd := transitive_order ht ha
  obtain ⟨m,hm⟩ := hd
  have hu : m ≤ 1 := by
    by_contra! h
    have := Nat.mul_le_mul_left (Nat.card H) (show 2 ≤ m by omega)
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with hm'|hm' <;> simp only [hm',mul_zero,mul_one] at hm <;> omega

end Septic.Price
