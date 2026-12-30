import Septic.CurveIndexPencilCritical
import Septic.NinetyMultiplicity

/-! Записка 04. §4. Ровно одна двойная метка над ненулевым критическим значением. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}

variable [CharZero M]

theorem pencil_double (hj : j = 1 ∨ j = 2) (M : Type) [Field M] [CharZero M] :
    (pencil j (criticalParameter j M)).rootMultiplicity (criticalMark j M) = 2 := by
  obtain ⟨_,hr,hd,hd'⟩ := critical_data hj M
  have he := Ninety.multiplicity_one (show (pencil j (criticalParameter j M)).derivative.IsRoot
    (criticalMark j M) from hd) hd'
  rw [derivative_rootMultiplicity_of_root (pencil_root.mpr hr)] at he
  omega

theorem pencil_only_double (hj : j = 1 ∨ j = 2) (hs : s ≠ 0)
    (hu : 1 < (pencil j s).rootMultiplicity x) :
    x = criticalMark j M ∧ s = criticalParameter j M := by
  obtain ⟨he,hd⟩ := (one_lt_rootMultiplicity_iff_isRoot
    (pencil_monic (j:=j) (by omega) s).ne_zero).mp hu
  have hh := pencil_root.mp he
  have hx := hh.critical hj hs hd
  refine ⟨hx,?_⟩
  rw [hh.solve (by omega),hx]
  exact ((critical_data hj M).2.1.solve (by omega)).symm

theorem pencil_simple (hj : j = 1 ∨ j = 2) (hs : s ≠ 0)
    (hc : s ≠ criticalParameter j M) (hx : OnPencil j s x) :
    (pencil j s).rootMultiplicity x = 1 := by
  have hp := (rootMultiplicity_pos (pencil_monic (j:=j) (by omega) s).ne_zero).mpr
    (pencil_root.mpr hx)
  apply le_antisymm _ hp
  exact le_of_not_gt fun hu => hc (pencil_only_double hj hs hu).2

end Septic.CurveIndex
