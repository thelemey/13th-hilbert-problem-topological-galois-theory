import Septic.CurveIndexNegativeZero
import Septic.CurveIndexAverage

/-! Записка 04. §6. Целый порядок неподвижной функции и стоимость семейства неподвижных сечений. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {τ : A7 →* (D ≃ₐ[k] D)} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
    [IsAlgClosed k] [CharZero k] [CharZero D] [FiniteDimensional F D]

omit [CharZero D] in
theorem fixed_order (h : CurveField k D)
    (t : inertia F w) (hz : z ≠ 0) (ht : t.val z = z) :
    (orderOf t : ℤ) ∣ placeOrder w.val z := by
  obtain ⟨χ,hi,hχ⟩ := tame h F w
  have hh := hχ t z hz
  rw [ht,div_self hz] at hh
  have hu := Ninety.unique hh (vone w)
  rw [← orderOf_injective χ hi]
  rcases Int.eq_nat_or_neg (placeOrder w.val z) with ⟨i,he|he⟩
  · rw [he,Int.natCast_dvd_natCast,orderOf_dvd_iff_pow_eq_one]
    rwa [he,zpow_natCast] at hu
  rw [he,dvd_neg,Int.natCast_dvd_natCast,orderOf_dvd_iff_pow_eq_one]
  rwa [he,zpow_neg,inv_eq_one,zpow_natCast] at hu

omit [CharZero D] in
theorem fixed_zeros (h : CurveField k D)
    (t : inertia F w) (hz : z ≠ 0) (hs : z ∈ divisorSpace k f) (ht : t.val z = z)
    {r : ℕ} (hr : f w.val % (orderOf t:ℤ) = r) : r ≤ zeros f z w := by
  have hh := zeros_order (w:=w) hz hs
  obtain ⟨n,hn⟩ := fixed_order h t hz ht
  have he : (zeros f z w:ℤ) % (orderOf t:ℤ) = r := by
    rw [hh,hn,add_comm,Int.add_mul_emod_self_left,hr]
  rw [← Int.natCast_emod,Int.ofNat_inj] at he
  exact he.symm.trans_le (Nat.mod_le _ _)

theorem fixed_cost {Y : Type} [MulAction A7 Y] [Fintype Y] {p r : ℕ}
    (h : CurveField k D) (π : A7 ≃* (D ≃ₐ[F] D)) (hπ : ∀ g y, π g y = τ g y)
    (hf : Preserved τ f) (hd : Degree k f m)
    (hz : z ≠ 0) (hs : z ∈ divisorSpace k f)
    (t : inertia F w) (hr : f w.val % (orderOf t:ℤ) = r)
    (x : Y) (hx : ∀ y, ∃ g : A7, g • x = y)
    (u : Fin p → Y) (hu : Function.Injective u)
    (ht : ∀ i g, g • x = u i → t.val (τ g z) = τ g z) :
    2520 * (p*r) ≤ Nat.card Y * (Nat.card (inertia F w) * m) := by
  obtain ⟨T,ht',he⟩ := zeros_degree h hd hz hs
  rw [← order_A7]
  refine le_trans (average_lower x hx u hu (fun g => zeros f (τ g z) w) ?_)
    (Nat.mul_le_mul_left _ (zeros_sum π hπ hf w ht' he))
  intro i g hg
  exact fixed_zeros h t ((map_ne_zero_iff (τ g) (τ g).injective).mpr hz)
    (hf.stable g hs) (ht i g hg) hr

end Septic.CurveIndex
