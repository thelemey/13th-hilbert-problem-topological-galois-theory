import Septic.WildPole

/-! Записка 56. §3. Последовательные приближения корня с одной и той же редукцией. -/
namespace Septic.Wild
open Finset Module Frobenius
open scoped Classical WithZero
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] {v : Valuation K ℤᵐ⁰} {w : Valuation L ℤᵐ⁰}
open Polynomial IntermediateField
open scoped IntermediateField
variable {b : K} {z : L}
    (hz : z^17-z = algebraMap K L b) (hg : K⟮z⟯ = ⊤)
variable [CharP L 17]
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private theorem shrink {r t : ℤᵐ⁰} (hr : r < 1) (ht : 0 < t) :
    ∃ n : ℕ, r^(17^n) < t := by
  by_cases hn : r = 0
  · exact ⟨0,by simpa [hn]⟩
  have he := (WithZero.log_lt_log hn (one_ne_zero : (1:ℤᵐ⁰) ≠ 0)).mpr hr
  rw [WithZero.log_one] at he
  let m := (-t.log).toNat
  have hl : m < 17^m := by
    have hh (n : ℕ) : n < 17^n := by
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ];omega
    exact hh m
  refine ⟨m,(WithZero.log_lt_log (pow_ne_zero _ hn) ht.ne').mp ?_⟩
  rw [WithZero.log_pow,nsmul_eq_mul]
  have hu := mul_le_mul_of_nonneg_left (show r.log ≤ -1 by omega)
    (Int.natCast_nonneg (17^m))
  omega

include hz

theorem step_approx (a : K) (n : ℕ) :
    ∃ u : K, z - algebraMap K L u = (z - algebraMap K L a) ^ (17^n) := by
  induction n with
  | zero => exact ⟨a,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u^17-b,?_⟩
    rw [pow_succ (17:ℕ) n,pow_mul,← hu,sub_pow_char,map_sub,map_pow,← hz]
    ring

theorem approximate (ha : ∃ a : K, w (z - algebraMap K L a) < 1)
    {t : ℤᵐ⁰} (ht : 0 < t) : ∃ u : K, w (z - algebraMap K L u) < t := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨n,hn⟩ := shrink ha ht
  obtain ⟨u,hu⟩ := step_approx hz a n
  exact ⟨u,by rw [hu,map_pow];exact hn⟩

end Septic.Wild
