import Septic.TorusCycles

/-! Записка 57. §4. Структура силовских подгрупп A₇ при всех нечётных простых. -/
namespace Septic.Torus
open Equiv Finset
open scoped Classical
variable {p m t : ℕ} [NeZero p]

theorem primeTracks (p : ℕ) [NeZero p] : Nonempty (Label ≃ Tracks p (7/p) (7%p)) :=
  ⟨Fintype.equivOfCardEq (by
    simp only [Label,Tracks,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,ZMod.card]
    rw [Nat.mul_comm,Nat.div_add_mod])⟩

omit [NeZero p] in
theorem odd_power (hp : p.Prime) (ho : Odd p) :
    ¬ p ^ (7/p + 1) ∣ 2520 := by
  by_cases h : p ≤ 7
  · have h2 := hp.two_le
    have he := Nat.odd_iff.mp ho
    rcases (show p = 3 ∨ p = 5 ∨ p = 7 by omega) with rfl|rfl|rfl <;> decide
  have he : 7/p = 0 := Nat.div_eq_of_lt (by omega)
  rw [he,zero_add,pow_one,show 2520 = (2^3)*(3^2)*5*7 by decide]
  simp only [hp.dvd_mul]
  have hn (a : ℕ) (ha : a ≤ 7) (hb : 0 < a) : ¬ p ∣ a :=
    fun h' => h ((Nat.le_of_dvd hb h').trans ha)
  exact fun hd => hd.elim (fun h => h.elim
    (fun h => h.elim (fun h => hn 2 (by decide) (by decide) (hp.dvd_of_dvd_pow h))
      (fun h => hn 3 (by decide) (by decide) (hp.dvd_of_dvd_pow h)))
    (hn 5 (by decide) (by decide))) (hn 7 le_rfl (by decide))

omit [NeZero p] in
theorem shifts_index {G : Type} [Group G] (hn : Nat.card G = 2520)
    (hp : p.Prime) (ho : Odd p) (f : Shifts p (7/p) →* G) (hf : Function.Injective f) :
    ¬ p ∣ f.range.index := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have he := Nat.card_congr (MonoidHom.ofInjective hf).toEquiv.symm
  rw [shifts_card] at he
  intro hd
  apply odd_power hp ho
  rw [← hn,← f.range.card_mul_index,he,pow_succ]
  exact Nat.mul_dvd_mul_left _ hd

omit [NeZero p] in
theorem odd_sylow [Fact p.Prime] (ho : Odd p) :
    ∃ P : Sylow p A7, Nonempty (Shifts p (7/p) ≃* P) := by
  obtain ⟨e⟩ := primeTracks p
  let f := evenCycles e ho
  have hf := evenCycles_injective e ho
  have hh : IsPGroup p f.range := IsPGroup.of_card
    ((Nat.card_congr (MonoidHom.ofInjective hf).toEquiv.symm).trans (shifts_card p (7/p)))
  exact ⟨hh.toSylow (shifts_index order_A7 Fact.out ho f hf),⟨MonoidHom.ofInjective hf⟩⟩

end Septic.Torus
