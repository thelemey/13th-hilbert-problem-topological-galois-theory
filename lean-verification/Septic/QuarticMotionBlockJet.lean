import Septic.QuarticMotionJetSum
import Septic.QuarticMotionBlockSums

/-! Записка 62. §5. Условия на первые приращения септики в точке с четырьмя значениями. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}

theorem jet_moment [CharZero (Resid V)] (hr : OverBase V r)
    (h : ∀ i, Jet r c (X i) (t i) (d i)) (hn : ∀ i, r (t i) ≠ 0)
    {n : ℕ} (hm : ∑ i, X i ^ (n+1) = 0) :
    ∑ i, (d i / r (t i)) * r (t i) ^ (n+1) = 0 := by
  have hh := Jet.sum univ (fun i => (h i).pow hr (n+1))
  rw [hm] at hh
  have he := Jet.zero_slope hr hh
  simp only [Nat.succ_sub_one] at he
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) :
    ((n+1 : ℕ) : Resid V) ≠ 0)
  rw [mul_zero,← he,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [pow_succ,← mul_assoc (d i / _),mul_right_comm _ _ (r (t i)),div_mul_cancel₀ _ (hn i)]
  ring

theorem block_jet [CharZero (Resid V)] (hr : OverBase V r)
    (h : ∀ i, Jet r c (X i) (t i) (d i)) (hn : ∀ i, r (t i) ≠ 0)
    (hx : Hamilton X) (hp : ∏ i, X i = -1) (hc : (univ.image (r ∘ t)).card = 4) :
    BlockSums (r ∘ t) d := by
  have hh : BlockSums (r ∘ t) (fun i => d i / r (t i)) := by
    apply block_moments
    intro j hj
    rw [hc] at hj
    cases j with
    | zero => simpa only [pow_zero,mul_one] using Jet.log_zero hr h hn hp
    | succ n =>
      apply jet_moment hr h hn
      have hu : n ≤ 2 := by omega
      interval_cases n
      · simpa using hx.1
      · exact hx.2.1
      exact hx.2.2
  simpa only [Function.comp_apply,div_mul_cancel₀ _ (hn _)] using hh.multiply (fun y => y)

end Septic.QuarticMotion
