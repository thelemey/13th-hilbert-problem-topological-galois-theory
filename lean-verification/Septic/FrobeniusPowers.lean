import Septic.FrobeniusFixedPairs
import Septic.NinetyCycleTypes

/-! Записка 54. §4. Число неподвижных меток по порядку каждой степени инерции. -/
namespace Septic.Frobenius
open Finset Equiv MulAction Subgroup
open scoped Classical
variable {p : Perm Label}

def fixedCount (e : ℕ) := if e = 1 then 7 else if e = 2 then 3 else if e = 4 then 1 else 0

def powerCount (d n : ℕ) := fixedCount (d / Nat.gcd d n)

theorem by_order (hs : Perm.sign p = 1)
    (ho : orderOf p = 1 ∨ orderOf p = 2 ∨ orderOf p = 4 ∨ orderOf p = 7) :
    numFix p = fixedCount (orderOf p) := by
  rw [numFix,Perm.card_fixedPoints]
  rcases ho with h|h|h|h
  · rw [orderOf_eq_one_iff.mp h,orderOf_one,Perm.cycleType_one]
    rfl
  · rw [Ninety.power_type (Or.inl rfl) h hs,h]
    rfl
  · rw [Ninety.power_type (Or.inr rfl) h hs,h]
    rfl
  · rw [Ninety.seven_type h,h]
    rfl

theorem divisor_cases {d e : ℕ} (hh : d = 2 ∨ d = 4 ∨ d = 7) (he : e ∣ d) :
    e = 1 ∨ e = 2 ∨ e = 4 ∨ e = 7 := by
  have hu : e ≤ 7 := (Nat.le_of_dvd (show 0 < d by omega) he).trans (by omega)
  rcases hh with rfl|rfl|rfl <;> interval_cases e <;> first | decide | contradiction

theorem power_count (hs : Perm.sign p = 1)
    (ho : orderOf p = 2 ∨ orderOf p = 4 ∨ orderOf p = 7) (n : ℕ) :
    numFix (p^n) = powerCount (orderOf p) n := by
  have hs' : Perm.sign (p^n) = 1 := by rw [map_pow,hs,one_pow]
  rw [by_order hs' (divisor_cases ho (orderOf_pow_dvd n)),orderOf_pow,powerCount]

end Septic.Frobenius
