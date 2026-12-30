import Septic.NinetyHodgeGenerators

/-! Записка 52. §4. Следы степеней четырёхцикла с транспозицией и семицикла. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

def rawTrace (p : Perm Label) : Pair :=
  atAxis p 0 0 + atAxis p 1 1 + atAxis p 2 2 + atAxis p 3 3 + atAxis p 4 4 +
    atAxis p 5 5 + atAxis p 6 6 + atAxis p 7 7 + atAxis p 8 8 + atAxis p 9 9

def tr4 : Fin 4 → Pair := ![(140,0),(0,0),(-28,0),(0,0)]
def tr7 : Fin 7 → Pair := ![(140,0),(-7,-7),(-7,-7),(-7,7),(-7,-7),(-7,7),(-7,7)]

set_option maxHeartbeats 2000000 in
theorem trace_four_table : ∀ i : Fin 4, rawTrace (fourCycle^i.val) = tr4 i := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem trace_seven_table : ∀ i : Fin 7, rawTrace (turn^i.val) = tr7 i := by
  decide +kernel

theorem trace_eq (s : k) (p : Perm Label) :
    (action s p).trace = read s (rawTrace p) / 14 := by
  simp [Matrix.trace,Matrix.diag_apply,action,rawTrace,read_add,Row,Fin.sum_univ_succ]
  ring

end Hodge

end Septic.Ninety
