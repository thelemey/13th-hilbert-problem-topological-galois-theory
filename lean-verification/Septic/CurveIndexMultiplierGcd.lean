import Septic.CurveIndexMultiplierNorm
import Mathlib.Data.Nat.GCD.Basic

/-! Записка 04. §2, лемма 3. Явные операции с коцепями и переход к НОД двух показателей. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}

theorem MultiplierKilled.mul_right (hm : MultiplierKilled c m) (n : ℕ) :
    MultiplierKilled c (m*n) := by
  obtain ⟨a,ha⟩ := hm
  refine ⟨fun g => a g ^ n,fun g s => ?_⟩
  dsimp only
  rw [← mul_pow,ha,mul_pow,pow_mul]

theorem MultiplierKilled.sub (hm : MultiplierKilled c m) (hn : MultiplierKilled c n)
    (h : n ≤ m) : MultiplierKilled c (m-n) := by
  obtain ⟨a,ha⟩ := hm
  obtain ⟨b,hb⟩ := hn
  refine ⟨fun g => a g / b g,fun g s => ?_⟩
  dsimp only
  rw [div_mul_div_comm,ha,hb,mul_div_mul_comm,div_eq_mul_inv,← pow_sub _ h]

theorem MultiplierKilled.gcd (hm : MultiplierKilled c m) (hn : MultiplierKilled c n) :
    MultiplierKilled c (Nat.gcd m n) := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    by_cases hz : m = 0
    · simpa [hz] using hn
    rw [Nat.gcd_rec]
    refine ih (n % m) (Nat.mod_lt n (Nat.pos_of_ne_zero hz)) ?_ hm
    rw [Nat.mod_eq_sub_mul_div]
    exact hn.sub (hm.mul_right _) (Nat.mul_div_le n m)

end Septic.CurveIndex
