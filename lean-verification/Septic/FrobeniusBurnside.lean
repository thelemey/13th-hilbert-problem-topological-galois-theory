import Septic.FrobeniusFlips
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Записка 54. §4. Лемма Бернсайда для орбит на парах, с порядком и без него. -/
namespace Septic.Frobenius
open Finset Equiv MulAction Subgroup
open scoped Classical
variable {p : Perm Label}

noncomputable def orderedCycles (p : Perm Label) :=
  Nat.card (Quotient (orbitRel (zpowers p) Ordered))

noncomputable def unorderedCycles (p : Perm Label) :=
  Nat.card (Quotient (orbitRel (zpowers p × ℤˣ) Ordered))

theorem sum_powers (p : Perm Label) (f : Perm Label → ℕ) :
    ∑ a : zpowers p, f a.val = ∑ n ∈ range (orderOf p), f (p^n) := by
  rw [← (finEquivZPowers (isOfFinOrder_of_finite p)).sum_comp
    (fun a : zpowers p => f a.val)]
  exact Fin.sum_univ_eq_sum_range (fun n => f (p^n)) _

theorem ordered_burnside (p : Perm Label) :
    orderedCycles p * orderOf p =
      ∑ n ∈ range (orderOf p), numFix (p^n) * (numFix (p^n) - 1) := by
  letI := Fintype.ofFinite (Quotient (orbitRel (zpowers p) Ordered))
  rw [orderedCycles,Nat.card_eq_fintype_card,← Fintype.card_zpowers,
    ← sum_card_fixedBy_eq_card_orbits_mul_card_group]
  rw [Fintype.card_zpowers,← sum_powers p (fun σ => numFix σ * (numFix σ - 1))]
  apply sum_congr rfl
  intro a _
  exact fixed_ordered a.val

theorem unordered_burnside (p : Perm Label) :
    unorderedCycles p * (orderOf p * 2) =
      ∑ n ∈ range (orderOf p), (numFix (p^n) * (numFix (p^n) - 1) +
        (numFix (p^(n*2)) - numFix (p^n))) := by
  letI := Fintype.ofFinite (Quotient (orbitRel (zpowers p × ℤˣ) Ordered))
  have hc : Fintype.card (zpowers p × ℤˣ) = orderOf p * 2 := by
    rw [Fintype.card_prod,Fintype.card_units_int,Fintype.card_zpowers]
  rw [unorderedCycles,Nat.card_eq_fintype_card,← hc,
    ← sum_card_fixedBy_eq_card_orbits_mul_card_group,Fintype.sum_prod_type]
  simp only [pow_mul]
  rw [← sum_powers p (fun σ => numFix σ * (numFix σ - 1) + (numFix (σ^2) - numFix σ))]
  apply sum_congr rfl
  intro a _
  rw [UnitsInt.univ,sum_insert (by decide : (1:ℤˣ) ∉ ({-1} : Finset ℤˣ)),sum_singleton,
    both_plus,both_minus]

end Septic.Frobenius
