import Septic.CurveIndexSliceValues
import Septic.NinetyMultiplicity

/-! Записка 04. §4. Единственный двойной корень в ненулевом критическом слое. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}

variable [CharZero M]

theorem Critical.doubled (h : Critical j x) (hj : j = 1 ∨ j = 2) :
    (slicePoly j (sliceValue j x)).rootMultiplicity x = 2 := by
  have hx : (slicePoly j (sliceValue j x)).IsRoot x := slice_root.mpr rfl
  have hd : (slicePoly j (sliceValue j x)).derivative.IsRoot x :=
    (slice_critical hj).mpr (.inr h)
  have he := Ninety.multiplicity_one hd (h.second hj _)
  rw [derivative_rootMultiplicity_of_root hx] at he
  omega

theorem Critical.unique (h : Critical j x) (hj : j = 1 ∨ j = 2)
    (hy : 1 < (slicePoly j (sliceValue j x)).rootMultiplicity y) : y = x := by
  obtain ⟨he,hd⟩ := (one_lt_rootMultiplicity_iff_isRoot
    (slice_monic (j:=j) (by omega) (sliceValue j x)).ne_zero).mp hy
  have hh := slice_root.mp he
  rcases (slice_critical hj).mp hd with ⟨rfl,rfl⟩|hu
  · exact (h.value_ne (.inr rfl) (by rw [← hh];norm_num [sliceValue])).elim
  exact hu.distinct h hj hh

theorem zero_slice :
    (slicePoly 2 (0:M)).rootMultiplicity 0 = 2 := by
  have hx : (slicePoly 2 (0:M)).IsRoot 0 := slice_root.mpr (by norm_num [sliceValue])
  have hd : (slicePoly 2 (0:M)).derivative.IsRoot 0 := (slice_critical (.inr rfl)).mpr (.inl ⟨rfl,rfl⟩)
  have he := Ninety.multiplicity_one hd (by norm_num [slicePoly,derivative_mul,derivative_pow])
  rw [derivative_rootMultiplicity_of_root hx] at he
  omega

theorem Critical.collision (h : Critical j x) (hj : j = 1 ∨ j = 2) :
    (slicePoly j (sliceValue j x)).rootMultiplicity x = 2 ∧
    ∀ y, y ≠ x → (slicePoly j (sliceValue j x)).rootMultiplicity y ≤ 1 :=
  ⟨h.doubled hj,fun _ hy => le_of_not_gt fun hu => hy (h.unique hj hu)⟩

end Septic.CurveIndex
