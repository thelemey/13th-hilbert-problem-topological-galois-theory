import Septic.QuarticMotionVolumes

/-! Записка 62. §6. Достаточность перестановок четырёх выбранных меток. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {M : Type} [Field M] {a b c d u v w : Fin 3 → M}

variable [CharZero M]

theorem four_volumes (f : Fin 4 → Fin 3 → M)
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → vol (u+f i) (v+f j) (w+f k) = 0) :
    vol (f 1 - f 0) (f 2 - f 0) (f 3 - f 0) = 0 := by
  have hh (i j k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
      (hjl : j ≠ l) (hkl : k ≠ l) : vol (f j - f i) (f k - f i) (w+f l) = 0 := by
    exact vol_step_two
      (vol_step_one (h i k l hik hil hkl) (h j k l hjk hjl hkl))
      (vol_step_one (h j i l hij.symm hjl hil) (h k i l hik.symm hkl hil))
      (vol_step_one (h k j l hjk.symm hkl hjl) (h i j l hij hil hjl))
  apply vol_step_three
  · apply hh <;> decide
  · apply hh <;> decide
  · apply hh <;> decide
  apply hh <;> decide

omit [CharZero M] in
theorem repeated_volume {i j k : Label} (f : Label → Fin 3 → M)
    (h : i = 0 ∨ j = 0 ∨ k = 0 ∨ i = j ∨ i = k ∨ j = k) :
    vol (f i - f 0) (f j - f 0) (f k - f 0) = 0 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [vol,Pi.sub_apply] <;> ring

end Septic.QuarticMotion
