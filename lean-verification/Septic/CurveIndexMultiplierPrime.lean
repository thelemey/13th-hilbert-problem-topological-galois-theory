import Septic.CurveIndexMultiplierLift
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Записка 04. §2, лемма 3. Снятие множителя при показателе, взаимно простом с индексом циклической подгруппы. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}

theorem HasMultiplier.index_order [Finite G] [IsAlgClosed k]
    [FiniteDimensional k V] [Nontrivial V] (ha : HasMultiplier A c)
    {r : ℕ} (h : ∃ g : G, orderOf g = r) :
    MultiplierKilled c (Nat.card G / r) := by
  obtain ⟨g,rfl⟩ := h
  have he := (Subgroup.zpowers g).index_mul_card
  rw [Nat.card_zpowers] at he
  rw [← he,Nat.mul_div_cancel _ (orderOf_pos g)]
  exact ha.cyclic g

theorem HasMultiplier.prime [Finite G] [IsAlgClosed k]
    [FiniteDimensional k V] [Nontrivial V] (ha : HasMultiplier A c)
    {p : ℕ} (hp : Nat.Prime p) (hd : p ∣ Nat.card G) : MultiplierKilled c (Nat.card G / p) := by
  letI : Fact p.Prime := ⟨hp⟩
  exact ha.index_order (exists_prime_orderOf_dvd_card' p hd)

theorem HasMultiplier.coprime_lift [Finite G] [IsAlgClosed k]
    [FiniteDimensional k V] [Nontrivial V] (ha : HasMultiplier A c)
    (h : MultiplierKilled c m) (g : G) (hg : Nat.Coprime m (Subgroup.zpowers g).index) :
    Linearizes A :=
  ha.lift (hg.gcd_eq_one ▸ h.gcd (ha.cyclic g))

end Septic.CurveIndex
