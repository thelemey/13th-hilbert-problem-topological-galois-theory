import Septic.Simple

/-! Записка 50. Семицикл сопряжён своему квадрату в A₇. -/
namespace Septic.Descent
open Equiv Equiv.Perm

set_option maxRecDepth 8192 in
theorem seven_normalizer : ∃ g r : A7, g^7 = 1 ∧ g ≠ 1 ∧ r*g = g^2*r := by
  let g : A7 := ⟨finRotate 7,finRotate_bit1_mem_alternatingGroup (n := 3)⟩
  let r : A7 := ⟨swap 1 4 * swap 1 2 * swap 3 5 * swap 3 6,by
    rw [mem_alternatingGroup,map_mul,map_mul,map_mul,sign_swap (by decide),
      sign_swap (by decide),sign_swap (by decide),sign_swap (by decide)]
    decide⟩
  exact ⟨g,r,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Septic.Descent
