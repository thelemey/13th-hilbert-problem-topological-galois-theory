import Septic.QuarticMotionInitialForm

/-! Записка 62. §8. Единственность порядка и вычисление вычета по начальному члену. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {K M : Type} [Field K] [Field M] {V : ValuationSubring M}
    {ρ : K →+* Resid V} {h x y : M} {s : Set M} {a b : K} {n m : ℤ}

namespace InitialForm

theorem nonnegative (hh : h ≠ 0) (h₀ : Reduces V h 0) (hx : InitialForm ρ h x n a)
    {t : Resid V} (hr : Reduces V x t) : 0 ≤ n := by
  by_contra! hn
  have ht := hx.shifted hh
  rw [div_eq_mul_inv,← zpow_neg] at ht
  have hu : Reduces V (h^(-n)) 0 := by
    have hu := h₀.pow (-n).toNat
    rw [zero_pow (by omega : (-n).toNat ≠ 0),← zpow_natCast,
      Int.toNat_of_nonneg (by omega : 0 ≤ -n)] at hu
    exact hu
  have hv := ht.unique (hr.mul hu)
  rw [mul_zero] at hv
  exact hx.1 ((map_eq_zero_iff ρ ρ.injective).mp hv)

theorem residue (hh : h ≠ 0) (h₀ : Reduces V h 0) (hx : InitialForm ρ h x n a)
    {t : Resid V} (hr : Reduces V x t) : t = if n = 0 then ρ a else 0 := by
  split
  next hn =>
    subst n
    exact hr.unique (by simpa using hx.shifted hh)
  next hn => exact hr.unique (hx.positive h₀ (lt_of_le_of_ne (hx.nonnegative hh h₀ hr) (Ne.symm hn)))

theorem unique (hh : h ≠ 0) (h₀ : Reduces V h 0) (hx : InitialForm ρ h x n a)
    (hy : InitialForm ρ h x m b) : n = m ∧ a = b := by
  have hne : x ≠ 0 := by
    intro he
    have hu := hx.shifted hh
    rw [he,zero_div] at hu
    exact hx.1 ((map_eq_zero_iff ρ ρ.injective).mp (hu.unique (Reduces.zero V)))
  have he : n = m := by
    have h₁ := (hx.div hh hy).nonnegative hh h₀ (t:=1) (by rw [div_self hne];exact Reduces.one V)
    have h₂ := (hy.div hh hx).nonnegative hh h₀ (t:=1) (by rw [div_self hne];exact Reduces.one V)
    omega
  subst m
  exact ⟨rfl,ρ.injective ((hx.shifted hh).unique (hy.shifted hh))⟩

end InitialForm

end Septic.QuarticMotion
