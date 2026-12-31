import Septic.CurveIndexArcBlocks
import Septic.CurveIndexLiftPermutations

/-! Записка 04. §2, лемма 3. Действия двух проверочных пар на блоках меток. -/
namespace Septic.CurveIndex
open PowerSeries Finset
open scoped Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F]
    {q : Fin 4 → F⟦X⟧} {w : Fin 3 → F⟦X⟧} {a : Fin 3 → F}
    {π : Equiv.Perm (Fin 4)} {τ : Equiv.Perm (Fin 3)} {β : F ≃ₐ[k] F} {t : F}
variable {d : F⟦X⟧} {b : F} {y : Fin 7 → F⟦X⟧} {γ : Equiv.Perm (Fin 7)}
open Equiv
variable {R : Type} [CommRing R] {u v z : F} {ω : k}

def headHalf : Perm (Fin 4) := swap 0 2 * swap 1 3
def headFlip : Perm (Fin 4) := swap 0 1 * swap 2 3
def headCycle : Perm (Fin 4) := swap 0 1 * swap 1 2
def tailCycle : Perm (Fin 3) := swap 0 1 * swap 1 2

theorem half_blocks : OnBlocks (liftRot^2).val headHalf 1 := by
  constructor <;> intro i <;> fin_cases i <;> decide

theorem flip_blocks : OnBlocks liftFlip.val headFlip 1 := by
  constructor <;> intro i <;> fin_cases i <;> decide

theorem first_blocks : OnBlocks liftFirst.val headCycle 1 := by
  constructor <;> intro i <;> fin_cases i <;> decide

theorem last_blocks : OnBlocks liftLast.val 1 tailCycle := by
  constructor <;> intro i <;> fin_cases i <;> decide

end Septic.CurveIndex
