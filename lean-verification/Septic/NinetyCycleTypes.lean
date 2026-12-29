import Septic.NinetySpectrum

/-! Записка 52. Порядки 2, 4 и 7 однозначно задают тип цикла в семилистном действии A₇. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical
variable {k : Type} [Field k]
open Equiv Equiv.Perm
variable {p q : Perm Label} {t : k} {j : Label → ℕ}

theorem power_type {d : ℕ} (hd : d = 2 ∨ d = 4) (ho : orderOf p = d) (hs : sign p = 1) :
    p.cycleType = d ::ₘ {2} := by
  have hh (n : ℕ) (hn : n ∈ p.cycleType) : n = 2 ∨ n = d := by
    have hl := two_le_of_mem_cycleType hn
    have hu := dvd_of_mem_cycleType hn
    rw [ho] at hu
    have h₄ : n ∣ 4 := hu.trans (by rcases hd with rfl|rfl <;> decide)
    have hle := Nat.le_of_dvd (by decide : 0 < 4) h₄
    rcases hd with rfl|rfl <;> interval_cases n <;> first | decide | contradiction
  have hm : d ∈ p.cycleType := by
    by_contra he
    have heq : p.cycleType.lcm ∣ 2 :=
      Multiset.lcm_dvd.mpr fun n hn => by
        rw [(hh n hn).resolve_right (fun h => he (h ▸ hn))]
    rw [lcm_cycleType,ho] at heq
    have h₂ : d = 2 := hd.resolve_right fun h => by rw [h] at heq; contradiction
    have hne : p ≠ 1 := fun h => by rw [h,orderOf_one,h₂] at ho; contradiction
    obtain ⟨n,hn⟩ := Multiset.card_pos_iff_exists_mem.mp (card_cycleType_pos.mpr hne)
    have hnd : n = d := (hh n hn).elim (fun h => h.trans h₂.symm) id
    exact he (hnd ▸ hn)
  obtain ⟨s,hc⟩ := Multiset.exists_cons_of_mem hm
  have hl : p.cycleType.sum ≤ 7 := by
    rw [sum_cycleType]
    exact p.support.card_le_univ
  rw [hc,Multiset.sum_cons] at hl
  have hr : s = Multiset.replicate s.card 2 := by
    apply Multiset.eq_replicate_card.mpr
    intro n hn
    have hu : n ≤ s.sum := Multiset.le_sum_of_mem hn
    have h := hh n (by rw [hc]; exact Multiset.mem_cons_of_mem hn)
    omega
  rw [sign_of_cycleType,hc,hr,Multiset.sum_cons,Multiset.card_cons,
    Multiset.sum_replicate,Multiset.card_replicate,smul_eq_mul] at hs
  rw [hr,Multiset.sum_replicate,smul_eq_mul] at hl
  have hcard : s.card = 1 := by
    have hn : s.card ≤ 2 := by omega
    rcases hd with rfl|rfl <;> interval_cases s.card <;> first | rfl | contradiction
  rw [hc,hr,hcard,Multiset.replicate_one]

theorem seven_type (ho : orderOf p = 7) : p.cycleType = {7} := by
  have hc : p.IsCycle := isCycle_of_prime_order' (by rw [ho]; decide) (by rw [ho]; decide)
  rw [hc.cycleType,← hc.orderOf,ho]

end Septic.Ninety
