import Septic.NinetyHodgeTable

/-! Записка 52. §4. Точные целочисленные проверки на образующих симметрической группы. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

abbrev turn := finRotate 7
abbrev flip := swap (5 : Label) 6

def dot (p : Perm Label) (i : Row) (a b c : Label) : Pair :=
    times (atAxis p i 0) (raw 0 a b c) +
    times (atAxis p i 1) (raw 1 a b c) +
    times (atAxis p i 2) (raw 2 a b c) +
    times (atAxis p i 3) (raw 3 a b c) +
    times (atAxis p i 4) (raw 4 a b c) +
    times (atAxis p i 5) (raw 5 a b c) +
    times (atAxis p i 6) (raw 6 a b c) +
    times (atAxis p i 7) (raw 7 a b c) +
    times (atAxis p i 8) (raw 8 a b c) +
    times (atAxis p i 9) (raw 9 a b c)

def rotateTest (i : Row) (a b c : Label) : Prop :=
  a < b → b < c →
  dot turn i a b c = times (14,0) (raw i (turn a) (turn b) (turn c))

instance (i : Row) (a b c : Label) : Decidable (rotateTest i a b c) := by
  unfold rotateTest
  infer_instance

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

theorem flip_check : ∀ i a b c, a < b → b < c →
    raw i (flip a) (flip b) (flip c) = bar (raw i a b c) := by
  decide +kernel

private theorem turn0 : ∀ a b c, rotateTest 0 a b c := by decide +kernel
private theorem turn1 : ∀ a b c, rotateTest 1 a b c := by decide +kernel
private theorem turn2 : ∀ a b c, rotateTest 2 a b c := by decide +kernel
private theorem turn3 : ∀ a b c, rotateTest 3 a b c := by decide +kernel
private theorem turn4 : ∀ a b c, rotateTest 4 a b c := by decide +kernel
private theorem turn5 : ∀ a b c, rotateTest 5 a b c := by decide +kernel
private theorem turn6 : ∀ a b c, rotateTest 6 a b c := by decide +kernel
private theorem turn7 : ∀ a b c, rotateTest 7 a b c := by decide +kernel
private theorem turn8 : ∀ a b c, rotateTest 8 a b c := by decide +kernel
private theorem turn9 : ∀ a b c, rotateTest 9 a b c := by decide +kernel

theorem turn_check (i : Row) : ∀ a b c, rotateTest i a b c := by
  fin_cases i
  · exact turn0
  · exact turn1
  · exact turn2
  · exact turn3
  · exact turn4
  · exact turn5
  · exact turn6
  · exact turn7
  · exact turn8
  · exact turn9

end Hodge

end Septic.Ninety
