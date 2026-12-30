import Septic.CurveIndexTurns

/-! Записка 04. §6. Одиночная тройка сохраняет 30 упорядоченных троек с точностью до вращения, двойная сохраняет 12. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm QuarticMotion
open scoped Classical
variable {p : ℕ} {t : Perm Label}

def singleTriples : Fin 30 → Fin 3 → Label :=
  ![![0,1,2],
    ![0,2,1],
    ![1,0,2],
    ![1,2,0],
    ![2,0,1],
    ![2,1,0],
    ![3,4,5],
    ![3,5,4],
    ![4,3,5],
    ![4,5,3],
    ![5,3,4],
    ![5,4,3],
    ![3,4,6],
    ![3,6,4],
    ![4,3,6],
    ![4,6,3],
    ![6,3,4],
    ![6,4,3],
    ![3,5,6],
    ![3,6,5],
    ![5,3,6],
    ![5,6,3],
    ![6,3,5],
    ![6,5,3],
    ![4,5,6],
    ![4,6,5],
    ![5,4,6],
    ![5,6,4],
    ![6,4,5],
    ![6,5,4]]

def doubleTriples : Fin 12 → Fin 3 → Label :=
  ![![0,1,2],
    ![0,2,1],
    ![1,0,2],
    ![1,2,0],
    ![2,0,1],
    ![2,1,0],
    ![3,4,5],
    ![3,5,4],
    ![4,3,5],
    ![4,5,3],
    ![5,3,4],
    ![5,4,3]]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem single_turns (hc : t.cycleType = {3}) :
    ∃ u : Fin 30 → Triple, Function.Injective u ∧ ∀ i, Turns t (u i) :=
  turn_family (j:=4) hc singleTriples (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
theorem double_turns (hc : t.cycleType = {3,3}) :
    ∃ u : Fin 12 → Triple, Function.Injective u ∧ ∀ i, Turns t (u i) :=
  turn_family (j:=7) hc doubleTriples (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Septic.CurveIndex
