import Septic.Triples
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Записка 62. §6. Два тождества альтернирования в размерности три. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {M : Type} [Field M] {a b c d u v w : Fin 3 → M}

def vol (a b c : Fin 3 → M) : M :=
  a 0*b 1*c 2 - a 0*b 2*c 1 - a 1*b 0*c 2 + a 1*b 2*c 0 + a 2*b 0*c 1 - a 2*b 1*c 0

theorem vol_step_one (ha : vol (u+a) v w = 0) (hb : vol (u+b) v w = 0) :
    vol (b-a) v w = 0 := by
  simp only [vol,Pi.add_apply,Pi.sub_apply] at *
  linear_combination hb - ha

variable [CharZero M]

theorem vol_step_two (h₁ : vol (b-a) (v+c) w = 0) (h₂ : vol (c-b) (v+a) w = 0)
    (h₃ : vol (a-c) (v+b) w = 0) : vol (b-a) (c-a) w = 0 := by
  apply mul_left_cancel₀ (by norm_num : (2:M) ≠ 0)
  simp only [vol,Pi.add_apply,Pi.sub_apply] at *
  linear_combination h₁ + h₂ + h₃

set_option maxHeartbeats 600000 in
theorem vol_step_three (h₁ : vol (b-a) (c-a) (w+d) = 0)
    (h₂ : vol (b-a) (d-a) (w+c) = 0) (h₃ : vol (c-a) (d-a) (w+b) = 0)
    (h₄ : vol (c-b) (d-b) (w+a) = 0) : vol (b-a) (c-a) (d-a) = 0 := by
  apply mul_left_cancel₀ (by norm_num : (3:M) ≠ 0)
  simp only [vol,Pi.add_apply,Pi.sub_apply] at *
  linear_combination h₁ - h₂ + h₃ - h₄

end Septic.QuarticMotion
