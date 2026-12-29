import Septic.TamePlaces

/-! Записка 52. Стабилизатор действует на старшем члене порядка n через n-ю степень касательного характера. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
open MulAction
variable {D : IntermediateField k M} {π : M}

theorem vdiv (hx : Value w x a) (hy : Value w y b) (hb : b ≠ 0) :
    Value w (x/y) (a/b) := by
  rw [Value,map_div₀]
  exact Reduces.div hx hy ((map_ne_zero (constResidue w)).mpr hb)

theorem vzpow (hx : Value w x a) (ha : a ≠ 0) (n : ℤ) :
    Value w (x^n) (a^n) := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_coe,zpow_natCast] using vpow hx n
  | negSucc n =>
    rw [zpow_negSucc,zpow_negSucc,← one_div,← one_div (a^(n+1))]
    exact vdiv (vone _) (vpow hx _) (pow_ne_zero _ ha)

theorem unit_value [IsAlgClosed k] (h : CurveField k M) (hx : w.val x = 1) :
    ∃ a : k, Value w x a ∧ a ≠ 0 := by
  obtain ⟨a,ha⟩ := value_exists h hx.le
  refine ⟨a,ha,fun he => ?_⟩
  rw [value_iff,he,map_zero,sub_zero,hx] at ha
  exact lt_irrefl _ ha

theorem leading_ratio [IsAlgClosed k] (h : CurveField k M) (g : inertia D w)
    (hn : π ≠ 0) (ho : placeOrder w.val π = 1)
    (hv : Value w (g.val π / π) a) (ha : a ≠ 0) (hx : x ≠ 0) :
    Value w (g.val x / x) (a ^ placeOrder w.val x) := by
  let n := placeOrder w.val x
  have hp := zpow_ne_zero n hn
  have ht : w.val (x / π^n) = 1 := by
    have hh : w.val x = w.val (π^n) := order_equal_val hx hp (by rw [order_zpow,ho,mul_one])
    rw [map_div₀,hh,div_self (val_ne_zero _ hp)]
  obtain ⟨u,hu,hu'⟩ := unit_value h ht
  have hh := vmul (vdiv (same_value g hu) hu hu') (vzpow hv ha n)
  rw [div_self hu',one_mul,map_div₀,map_zpow₀,div_zpow] at hh
  have he : g.val x / (g.val π)^n / (x / π^n) * ((g.val π)^n / π^n) = g.val x / x := by
    have := zpow_ne_zero n ((map_ne_zero g.val).mpr hn)
    field_simp
  rw [he] at hh
  exact hh

end Septic.Ninety
