import Septic.CurveIndexSmallProduct
import Septic.PriceElementaryDivisor

/-! Записка 04. §4. В малой степени дивизор произведения координат приведён. -/
namespace Septic.CurveIndex
open Finset MulAction Price
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
    {x : Fin 7 → D} {H : Type} [Group H] [MulAction H (Point k D)]

variable [Finite H] [CharZero D] [IsAlgClosed k]

theorem simple_divisor (h : CurveField k D) (hd : Degree k f m)
    (hs : a ∈ divisorSpace k f) (hn : a ≠ 0)
    (ho : SevenLengths H (Point k D) true 2520)
    (hu : m < 720) (hi : ∀ g : H, ∀ w : Point k D, zeros f a (g • w) = zeros f a w)
    (w : Point k D) : zeros f a w ≤ 1 := by
  obtain ⟨T,ht,he⟩ := zeros_degree h hd hn hs
  by_contra! hh
  have hp (g : H) : 0 < zeros f a (g • w) / 2 := by rw [hi];omega
  have hl := (a7_length ho w).trans (full_orbit_le (fun u => zeros f a u / 2)
    (fun g => ht _ (by rw [hi];omega)) hp)
  have hx : 360 ≤ ∑ u ∈ T, zeros f a u / 2 := hl
  have hc : 2 * ∑ u ∈ T, zeros f a u / 2 ≤ m := by
    rw [mul_sum,← he]
    exact sum_le_sum fun u _ => Nat.mul_div_le _ _
  omega

theorem simple_product (h : CurveField k D) (hd : Degree k f m)
    (hs : SignedCoordinates (k:=k) H f x) (hz : ∀ i, x i ≠ 0)
    (ho : SevenLengths H (Point k D) true 2520) (hp : 0 < m) (hu : m < 120)
    (w : Point k D) : zeros (timesDiv 7 f) (∏ i, x i) w ≤ 1 := by
  have hh := product_candidates ho (signed_product h hd hs hz) hp hu
  have ht := series_prod hs.1
  rw [Fintype.card_fin] at ht
  refine simple_divisor h (hd.times 7) ht (prod_ne_zero_iff.mpr (fun i _ => hz i))
    ho (by omega) ?_ w
  intro g u
  obtain ⟨σ,p,c,hσ,hc,he⟩ := hs.2.2 g u
  simp only [zeros,timesDiv,hs.2.1,placeOrder]
  rw [hσ,map_prod]
  simp only [he,prod_mul_distrib,prod_const]
  rw [Equiv.prod_comp p x,map_mul,map_pow,hc,one_pow,one_mul]

end Septic.CurveIndex
