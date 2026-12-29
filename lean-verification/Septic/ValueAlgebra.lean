import Septic.PlaceValue
import Septic.ClassExt

/-! Записка 49, §7. Арифметика специализаций и сохранение неравенства на открытом множестве. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {p : F} {x y : M} {v : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine Diagram Deformation Twist InvariantForm Cubic
variable {o w : Place F M} {a b : F}
open Filter

namespace Value

theorem unique (hx : Value w x a) (hy : Value w x b) : a = b :=
  residue_unique (value_iff.mp hx) (value_iff.mp hy)

theorem const (w : Place F M) (a : F) : Value w (algebraMap F M a) a := value_const w a

theorem number (w : Place F M) (n : ℕ) : Value w (n:M) (n:F) := by
  simpa only [map_natCast] using const w (n:F)

theorem add (hx : Value w x a) (hy : Value w y b) : Value w (x+y) (a+b) := by
  unfold Value at *
  rw [map_add]
  exact hx.add hy

theorem neg (hx : Value w x a) : Value w (-x) (-a) := by
  unfold Value at *
  rw [map_neg]
  exact hx.negative

theorem sub (hx : Value w x a) (hy : Value w y b) : Value w (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem mul (hx : Value w x a) (hy : Value w y b) : Value w (x*y) (a*b) := by
  unfold Value at *
  rw [map_mul]
  exact hx.mul hy

theorem pow (hx : Value w x a) (n : ℕ) : Value w (x^n) (a^n) := by
  unfold Value at *
  rw [map_pow]
  exact hx.pow n

theorem div (hx : Value w x a) (hy : Value w y b) (hb : b ≠ 0) : Value w (x/y) (a/b) := by
  unfold Value at *
  rw [map_div₀]
  exact hx.div hy ((map_ne_zero_iff _ (constResidue w).injective).mpr hb)

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M)
include h

theorem general (x : M) : ∀ᶠ w : Place F M in cofinite, ∃ a : F, Value w x a := by
  by_cases hx : x = 0
  · subst x
    exact Eventually.of_forall fun w => ⟨0,by simpa only [map_zero] using const w 0⟩
  filter_upwards [eventual_unit h hx] with w hw
  exact value_exists h hw.le

theorem compare (x y : M) : ∀ᶠ w : Place F M in cofinite,
    ∀ a b, Value w x a → Value w y b → (a = b ↔ x = y) := by
  by_cases hx : x = y
  · subst y
    exact Eventually.of_forall fun _ _ _ ha hb => iff_of_true (ha.unique hb) rfl
  filter_upwards [eventual_unit h (sub_ne_zero.mpr hx)] with w hw a b ha hb
  refine iff_of_false (fun he => ?_) hx
  have hh := value_iff.mp (ha.sub hb)
  rw [he,sub_self,map_zero,sub_zero,hw] at hh
  exact lt_irrefl _ hh

end Value

end Septic.Pic
