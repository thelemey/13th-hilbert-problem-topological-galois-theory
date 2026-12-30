import Septic.QuarticMotionLogTube
import Septic.QuarticMotionSheets

/-! Записка 62. §9. Равномощность любых двух слоёв над произведением проколотых дисков. -/
namespace Septic.QuarticMotion
open Function Set Topology
open scoped Classical

theorem fiber_card_eq {Y : Type} [TopologicalSpace Y] {p : Y → punctured}
    (hp : IsCoveringMap p) (z w : punctured) :
    Nat.card {y : Y // p y = z} = Nat.card {y : Y // p y = w} := by
  obtain ⟨a,rfl⟩ := exp_onto z
  obtain ⟨b,rfl⟩ := exp_onto w
  let e (u : logTube) := Equiv.ofBijective _ (sheet_bijective hp expThree u)
  exact Nat.card_congr ((e a).symm.trans (e b))

end Septic.QuarticMotion
