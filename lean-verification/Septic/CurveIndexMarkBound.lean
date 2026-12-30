import Septic.CurveIndexMarkField
import Septic.PricePencil

/-! Записка 04. §4. Верхняя оценка степени модуля через степени сечений. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
variable {a b : M} {i l : Label}
open Price
variable {f : Valuation M ℤᵐ⁰ → ℤ} {m : ℕ}

def numerator (j : ℕ) (a : M) := if j = 1 then -(a^7) else a^7

theorem modulus_quotient (hj : j = 1 ∨ j = 2) (hb : b ≠ 0) :
    modulus j a b = numerator j a / b^(7-j) := by
  rcases hj with rfl|rfl <;> norm_num [modulus,numerator] <;> field_simp

theorem times_commute (f : Valuation M ℤᵐ⁰ → ℤ) (i j : ℕ) :
    timesDiv i (timesDiv j f) = timesDiv j (timesDiv i f) := by
  funext w
  exact mul_left_comm _ _ _

theorem modulus_upper [CharZero M] [IsAlgClosed k]
    (h : CurveField k M) (hj : j = 1 ∨ j = 2) (hd : Degree k f m)
    (hu : a ∈ divisorSpace k (timesDiv (7-j) f)) (hv : b ∈ divisorSpace k (timesDiv 7 f))
    (hb : b ≠ 0) (ht : Transcendental k (modulus j a b)) :
    finrank k⟮modulus j a b⟯ M ≤ 7 * ((7-j)*m) := by
  have hn : numerator j a ∈ divisorSpace k (timesDiv 7 (timesDiv (7-j) f)) := by
    unfold numerator
    split
    · exact Submodule.neg_mem _ (series_pow hu 7)
    exact series_pow hu 7
  have hh := series_pow hv (7-j)
  rw [times_commute] at hh
  rw [modulus_quotient hj hb] at ht ⊢
  exact Price.pencil_degree h ((hd.times _).times 7) hn hh ht

theorem trinomial_lower [CharZero k] [CharZero M] [IsAlgClosed k]
    (h : CurveField k M) (hj : j = 1 ∨ j = 2) (hd : Degree k f m)
    (he : orderedPoly z = sparse j a b)
    (hu : a ∈ divisorSpace k (timesDiv (7-j) f)) (hv : b ∈ divisorSpace k (timesDiv 7 f))
    (hb : b ≠ 0) (hl : z l ≠ 0) (ht : Transcendental k (z i / z l)) :
    (if j = 1 then 120 else 144) ≤ m := by
  have ha := middle_ne he hl ht
  have hs := modulus_trans hj he ha hb ht
  have hh := (modulus_lower h hj he ha hb hs).trans (modulus_upper h hj hd hu hv hb hs)
  rcases hj with rfl|rfl <;> norm_num at hh ⊢ <;> omega

end Septic.CurveIndex
