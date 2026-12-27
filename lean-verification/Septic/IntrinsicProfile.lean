import Septic.LocalFormula

/-! Записка 45. Знаки двух неотмеченных меток совпадают тогда и
только тогда, когда отношение исходных корней имеет вычет один.
Критерий не зависит от выбора конечной карты и общего множителя. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {y t : Label → M} {p q s : M}

def IntrinsicProfile (v : Valuation M ℤᵐ⁰) (y t : Label → M) (p : M) (d : SignProfile) : Prop :=
  (∀ i, d.mark = some i ↔ 0 < fiberMult v p (t i)) ∧
  ∀ i j, d.mark ≠ some i → d.mark ≠ some j →
    ((i ∈ d.A ↔ j ∈ d.A) ↔ v (y i / y j - 1) < 1)

namespace SignLimit
variable {u : Label → Resid v.valuationSubring} {U r : Resid v.valuationSubring}
    {d : SignProfile} (h : SignLimit v t (fiberVector y t q) p q s u U r d)
include h

theorem label_reduction {i : Label} (hi : d.mark ≠ some i) :
    Reduces v.valuationSubring (y i) (if i ∈ d.A then r else -r) := by
  have hn := sub_ne_zero.mpr (mt (h.marked i).mpr hi)
  have he := (h.values i).div ((h.labels i).sub h.right) hn
  rw [fiberVector,mul_div_cancel_right₀ _ (((h.labels i).sub h.right).ne_zero hn)] at he
  by_cases ha : i ∈ d.A <;>
    simpa only [signedValue,ha,if_true,if_false,mul_neg,neg_div,mul_div_cancel_right₀ _ hn] using he

theorem intrinsic [CharZero (Resid v.valuationSubring)] (hy : BranchFiber y t p q s) :
    IntrinsicProfile v y t p d := by
  constructor
  · intro i
    rw [h.marked,fiberMult,← sub_eq_zero,← ((h.labels i).sub h.left).val_lt,
      ← order_pos v (hy.left i)]
    omega
  · intro i j hi hj
    have hn : (if j ∈ d.A then r else -r) ≠ 0 := by
      split <;> simp [h.scale]
    have he := ((h.label_reduction hi).div (h.label_reduction hj) hn).sub
      (Reduces.one v.valuationSubring)
    rw [he.val_lt,sub_eq_zero,div_eq_one_iff_eq hn]
    have ha : r ≠ -r := by
      intro hh
      exact mul_ne_zero (two_ne_zero : (2 : Resid v.valuationSubring) ≠ 0) h.scale
        (by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact hh)
    by_cases h₁ : i ∈ d.A <;> by_cases h₂ : j ∈ d.A <;> simp [h₁,h₂,ha,ha.symm]

end SignLimit
end Septic
