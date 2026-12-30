import Septic.NinetyHodgeCoordinates
import Septic.NinetyHodgeCheck

/-! Записка 52. §4. Семицикл сохраняет половину, транспозиция меняет её на противоположную. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

theorem read_bar (s : k) (v : Pair) : read s (bar v) = read (-s) v := by
  simp [read,bar]

theorem read_add (s : k) (v w : Pair) : read s (v+w) = read s v + read s w := by
  simp only [read,Prod.fst_add,Prod.snd_add,Int.cast_add]
  ring

theorem read_times (hs : s^2 = -7) (v w : Pair) :
    read s (times v w) = read s v * read s w := by
  simp only [read,times,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  linear_combination -(v.2:k)*w.2 * hs

variable [CharZero k]

theorem sends_flip (s : k) : Sends s flip (-s) := by
  have he : action s flip = 1 := by
    rw [← action_one s]
    ext i j
    have hh : atAxis flip i j = atAxis 1 i j := by
      have hh' : ∀ i j, atAxis flip i j = atAxis 1 i j := by decide +kernel
      exact hh' i j
    simp only [action,of_apply,hh]
  apply sends_of_sorted
  intro i a b c hab hbc
  simp [he,Matrix.one_apply,coeff,flip_check i a b c hab hbc,read_bar]

set_option maxHeartbeats 800000 in
theorem sends_turn (hs : s^2 = -7) : Sends s turn s := by
  apply sends_of_sorted
  intro i a b c hab hbc
  have hh := congrArg (read s) (turn_check i a b c hab hbc)
  simp only [dot,read_add,read_times hs] at hh
  have ht : read s (14,0) = 14 := by norm_num [read]
  rw [ht] at hh
  simp only [coeff,action,Matrix.of_apply]
  simp [Row,Fin.sum_univ_succ] at hh ⊢
  linear_combination -hh/196

end Hodge

end Septic.Ninety
