import Septic.Reduction
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.FieldSimp

/-! Записка 62. §8. Порядок и ведущий коэффициент относительно одного параметра. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {K M : Type} [Field K] [Field M] {V : ValuationSubring M}
    {ρ : K →+* Resid V} {h x y : M} {s : Set M} {a b : K} {n m : ℤ}

def InitialForm (ρ : K →+* Resid V) (h x : M) (n : ℤ) (a : K) :=
  a ≠ 0 ∧ ∃ u, Reduces V u (ρ a) ∧ x = h^n*u

namespace InitialForm

theorem div (hh : h ≠ 0) (hx : InitialForm ρ h x n a) (hy : InitialForm ρ h y m b) :
    InitialForm ρ h (x/y) (n-m) (a/b) := by
  obtain ⟨ha,u,hu,rfl⟩ := hx
  obtain ⟨hb,v,hv,rfl⟩ := hy
  refine ⟨div_ne_zero ha hb,u/v,?_,?_⟩
  · rw [map_div₀]
    exact hu.div hv ((map_ne_zero_iff ρ ρ.injective).mpr hb)
  rw [zpow_sub₀ hh]
  exact mul_div_mul_comm _ _ _ _

theorem shifted (hh : h ≠ 0) (hx : InitialForm ρ h x n a) :
    Reduces V (x / h^n) (ρ a) := by
  obtain ⟨_,u,hu,rfl⟩ := hx
  rwa [mul_div_cancel_left₀ _ (zpow_ne_zero _ hh)]

theorem positive (hh : Reduces V h 0) (hn : 0 < n) (hx : InitialForm ρ h x n a) :
    Reduces V x 0 := by
  obtain ⟨_,u,hu,rfl⟩ := hx
  lift n to ℕ using hn.le
  rw [zpow_natCast]
  have ht := (hh.pow n).mul hu
  rw [zero_pow (by omega : n ≠ 0),zero_mul] at ht
  exact ht

theorem quotient (hh : h ≠ 0) (h₀ : Reduces V h 0) (hx : InitialForm ρ h x n a)
    (hy : InitialForm ρ h y m b) (hlt : m < n) : Reduces V (x/y) 0 :=
  (hx.div hh hy).positive h₀ (sub_pos.mpr hlt)

end InitialForm

end Septic.QuarticMotion
