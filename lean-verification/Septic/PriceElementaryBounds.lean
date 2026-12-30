import Septic.PriceElementaryDivisor
import Septic.PriceSevenAction

/-! Записка 58. §9. Оценки §9 через нули элементарных симметрических многочленов. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
namespace Elementary
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
variable {x : Fin 7 → D} {H : Type} [Group H] [MulAction H (Point k D)]

variable [Finite H] [CharZero D] [IsAlgClosed k]

theorem lower_alt (h : CurveField k D) (hd : Degree k f m) (hp : 0 < m)
    (hs : SignedCoordinates (k:=k) H f x) (ho : SevenLengths H (Point k D) true 2520)
    {i j : Fin 7} (hj : x j ≠ 0) (ht : Transcendental k (x i / x j)) : 60 ≤ m := by
  by_contra! hu
  have hh : Common x := vanish h hd hs (fun _ => a7_block ho hp hu)
  exact ht (power_constant hh.moments i j hj)

theorem lower_sym (h : CurveField k D) (hd : Degree k f m) (hp : 0 < m)
    (hs : SignedCoordinates (k:=k) H f x) (ho : SevenLengths H (Point k D) false 5040)
    (hz : ∀ i, x i ≠ 0) {i j : Fin 7} (ht : Transcendental k (x i / x j)) : 120 ≤ m := by
  by_contra! hu
  have h₇ := top_nonzero h hd hs hz
  have hh : Common x := vanish h hd hs (fun _ => s7_block ho hp hu h₇)
  exact ht (power_constant hh.moments i j (hz j))

open Equiv MulAction Ninety Pic
open scoped Septic.Ninety
variable {F : IntermediateField k D} [FiniteDimensional F D] [CharZero k]
    {φ : (D ≃ₐ[F] D) →* Perm (Fin 7)} {alt : Bool}

theorem lower (h : CurveField k D)
    (hi : Function.Injective φ) (hs : alt = true → ∀ g, Perm.sign (φ g) = 1)
    (hb : Nat.card (D ≃ₐ[F] D) = if alt then 2520 else 5040)
    (hd : Degree k f m) (hp : 0 < m) (hx : ∀ i, x i ∈ divisorSpace k f)
    (hf : ∀ (g : D ≃ₐ[F] D) (w : Place k D), f (g • w).val = f w.val)
    (hσ : ∀ g : D ≃ₐ[F] D, (∀ i, g (x i) = x (φ g i)) ∨ (∀ i, g (x i) = -x (φ g i)))
    (hz : ∀ i, x i ≠ 0) {i j : Fin 7} (ht : Transcendental k (x i / x j)) :
    (if alt then 60 else 120) ≤ m := by
  have he := lengths_from_action h hi hs
  rw [hb] at he
  have hu := signed_action hx hf hσ
  cases alt
  · exact lower_sym h hd hp hu he hz ht
  exact lower_alt h hd hp hu he (hz j) ht

end Elementary

end Septic.Price
