import Septic.Simple
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.CharP.Basic

/-! Записка 59. §§3–4. Критерий Коши, единственность простого делителя и собственность подгруппы. -/
namespace Septic.Places
variable {G : Type} [Group G] {H : Subgroup G} {p : ℕ}

def Supported (p : ℕ) (H : Subgroup G) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ Nat.card H → p = q

theorem supported_of_orders {R : Type} [Field R] [Finite G]
    (h : ∀ g ∈ H, g ≠ 1 → (orderOf g : R) = 0) : Supported (ringChar R) H := by
  intro q hq hd
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' q hd
  have he : orderOf g.val = q := (Subgroup.orderOf_coe g).trans hg
  have hv := h _ g.property (fun e => hq.ne_one (he.symm.trans (orderOf_eq_one_iff.mpr e)))
  rw [he] at hv
  exact ((Nat.dvd_prime hq).mp ((CharP.cast_eq_zero_iff R _ _).mp hv)).resolve_left
    CharP.ringChar_ne_one

theorem Supported.power [Finite G] (h : Supported p H) : ∃ n : ℕ, Nat.card H = p^n := by
  have hn : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have he (q : ℕ) (hq : q ∈ (Nat.card H).primeFactorsList) : q = p := by
    obtain ⟨ha,hb⟩ := (Nat.mem_primeFactorsList hn).mp hq
    exact (h q ha hb).symm
  refine ⟨(Nat.card H).primeFactorsList.length,?_⟩
  rw [← List.prod_replicate,← List.eq_replicate_of_mem he,Nat.prod_primeFactorsList hn]

theorem Supported.pGroup [Finite G] (h : Supported p H) : IsPGroup p H := by
  obtain ⟨_,he⟩ := h.power
  exact IsPGroup.of_card he

theorem Supported.trivial [Finite G] (h : Supported p H) (hp : ¬ p ∣ Nat.card G) : H = ⊥ := by
  rw [← Subgroup.card_eq_one]
  by_contra hn
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hn
  exact hp ((h q hq hd).symm ▸ hd.trans H.card_subgroup_dvd_card)

theorem Supported.proper (h : Supported p H) (hc : Nat.card G = 2520) : H ≠ ⊤ := by
  rintro rfl
  have ht : Nat.card (⊤ : Subgroup G) = 2520 := by rw [Subgroup.card_top,hc]
  have h₂ := h 2 Nat.prime_two (by rw [ht];decide)
  have h₃ := h 3 Nat.prime_three (by rw [ht];decide)
  exact (by decide : (2:ℕ) ≠ 3) (h₂.symm.trans h₃)

end Septic.Places
