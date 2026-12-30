import Septic.PriceSignedCoordinates
import Septic.PriceMomentSeven

/-! Записка 58. §9. Обе нижние границы для стандартной гиперплоскости с разрешённым знаком. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
variable {x : Fin 7 → D}
variable {H : Type} [Group H] [MulAction H (Point k D)]

variable [Finite H] [CharZero D] [IsAlgClosed k]

omit [Finite H] in
theorem standard_moments (h : CurveField k D)
    (hd : Degree k f m) (hs : SignedCoordinates (k:=k) H f x)
    (hb : ∀ j, 0 < j → j ≤ 6 → ¬ Realized H (Point k D) (j*m)) : Cost.Moments 6 x := by
  intro j
  by_contra hn
  exact hb _ (Nat.succ_pos j.val) (by omega) (signed_sum h hd hs hn)

theorem a7_standard (h : CurveField k D) (hd : Degree k f m) (hp : 0 < m)
    (hs : SignedCoordinates (k:=k) H f x) (ho : SevenLengths H (Point k D) true 2520)
    {i j : Fin 7} (hj : x j ≠ 0) (ht : Transcendental k (x i / x j)) : 60 ≤ m := by
  by_contra! hu
  have hh := standard_moments h hd hs (fun _ => a7_block ho hp hu)
  exact ht (power_constant hh i j hj)

theorem s7_standard (h : CurveField k D) (hd : Degree k f m) (hp : 0 < m)
    (hs : SignedCoordinates (k:=k) H f x) (ho : SevenLengths H (Point k D) false 5040)
    (hz : ∀ i, x i ≠ 0) {i j : Fin 7} (ht : Transcendental k (x i / x j)) : 120 ≤ m := by
  by_contra! hu
  have h₇ := signed_product h hd hs hz
  have hh := standard_moments h hd hs (fun _ => s7_block ho hp hu h₇)
  exact ht (power_constant hh i j (hz j))

end Septic.Price
