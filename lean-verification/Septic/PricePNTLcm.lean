import Mathlib.NumberTheory.VonMangoldt
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Factorization.Basic

/-! Записка 58. §3. Логарифм НОК как сумма функции Мангольдта. -/
namespace Septic.Price
open Finset
open scoped Nat ArithmeticFunction.vonMangoldt
namespace Counting
variable {n p k : ℕ}

open ArithmeticFunction (vonMangoldt_sum vonMangoldt_eq_zero_iff vonMangoldt_nonneg)

def L (n : ℕ) := (Icc 1 n).lcm id

noncomputable def psi (n : ℕ) := ∑ d ∈ Icc 1 n, Λ d

theorem lcm_pos (n : ℕ) : 0 < L n :=
  Nat.pos_of_ne_zero ((lcm_ne_zero_iff (s:=Icc 1 n) (f:=id)).mpr fun _ h => Nat.ne_of_gt (mem_Icc.mp h).1)

theorem lcm_factorial (n : ℕ) : L n ∣ n ! :=
  Finset.lcm_dvd (f:=id) fun _ h => Nat.dvd_factorial (mem_Icc.mp h).1 (mem_Icc.mp h).2

theorem prime_power_le (hp : p.Prime) (hk : 0 < k) (hd : p^k ∣ L n) : p^k ≤ n := by
  suffices hh : ∀ s : Finset ℕ, s ⊆ Icc 1 n → p^k ∣ s.lcm id → p^k ≤ n from
    hh _ (Subset.refl _) hd
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ h
    rw [lcm_empty,Nat.dvd_one] at h
    exact ((one_lt_pow₀ hp.one_lt hk.ne').ne' h).elim
  | @insert a s _ ih =>
    intro hs h
    have ha := mem_Icc.mp (hs (mem_insert_self _ _))
    have ht : s ⊆ Icc 1 n := (subset_insert _ _).trans hs
    have hz : s.lcm id ≠ 0 :=
      lcm_ne_zero_iff.mpr fun _ hi => (show 0 < _ from (mem_Icc.mp (ht hi)).1).ne'
    rw [lcm_insert] at h
    change p ^ k ∣ a.lcm (s.lcm id) at h
    have hn : a ≠ 0 := Nat.ne_of_gt ha.1
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hn hz),
      Nat.factorization_lcm hn hz] at h
    change k ≤ max (a.factorization p) ((s.lcm id).factorization p) at h
    rw [le_max_iff] at h
    rcases h with h|h
    · exact (Nat.le_of_dvd ha.1 ((hp.pow_dvd_iff_le_factorization hn).mpr h)).trans ha.2
    exact ih ht ((hp.pow_dvd_iff_le_factorization hz).mpr h)

theorem psi_log (n : ℕ) : psi n = Real.log (L n) := by
  rw [psi,← vonMangoldt_sum]
  apply Finset.sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_lcm (f:=id) hd,(lcm_pos n).ne'⟩
  intro d hd hn
  apply vonMangoldt_eq_zero_iff.mpr
  intro h
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff d).mp h
  exact hn (mem_Icc.mpr ⟨pow_pos hp.pos _,prime_power_le hp hk (Nat.mem_divisors.mp hd).1⟩)

theorem psi_nonneg (n : ℕ) : 0 ≤ psi n :=
  sum_nonneg fun _ _ => vonMangoldt_nonneg

theorem psi_mono : Monotone psi := by
  intro a b hab
  unfold psi
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hab)
    (fun _ _ _ => vonMangoldt_nonneg)

end Counting

end Septic.Price
