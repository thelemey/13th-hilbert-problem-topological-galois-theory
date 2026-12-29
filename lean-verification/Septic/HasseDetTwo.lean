import Septic.HasseLUDeterminant
import Septic.HasseFactorsTwo

/-! Записка 55. §5. Формула (6) и след для r = 2. -/
namespace Septic.HasseWitt
variable (k : Type) [Field k] [CharP k 17]

namespace Table2

def perm : Equiv.Perm (Fin 90) :=
  Equiv.swap 0 1 *
    Equiv.swap 1 3 *
    Equiv.swap 6 7 *
    Equiv.swap 10 11 *
    Equiv.swap 17 18 *
    Equiv.swap 20 21 *
    Equiv.swap 25 26

theorem sign : perm.sign = -1 := by
  simp only [perm,map_mul]
  rw [Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  simp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem perm_spec : ∀ i : Fin 90, (perm i).val = digit 8 rowNumbers i.val := by decide +kernel

theorem determinant : (hasse k false data 90).det = 13 := by
  rw [asMatrix_eq k bounds read]
  have h := asMatrix_det k (by decide : 90 ≤ 195) shape multiplication perm perm_spec
  rw [sign,upper_det] at h
  norm_num at h
  linear_combination -h - Frobenius.seventeen_eq_zero k

theorem trace : (hasse k false data 90).trace = 4 := by
  rw [asMatrix_eq k bounds read,asMatrix_trace,diagonalSum]
  norm_num

end Table2

end Septic.HasseWitt
