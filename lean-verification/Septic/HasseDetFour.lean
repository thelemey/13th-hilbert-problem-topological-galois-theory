import Septic.HasseLUDeterminant
import Septic.HasseFactorsFour

/-! Записка 55. §5. Формула (6) и след для r = 4. -/
namespace Septic.HasseWitt
variable (k : Type) [Field k] [CharP k 17]

namespace Table4

def perm : Equiv.Perm (Fin 195) :=
  Equiv.swap 15 16 *
    Equiv.swap 41 42 *
    Equiv.swap 67 68 *
    Equiv.swap 69 70 *
    Equiv.swap 81 82 *
    Equiv.swap 142 143 *
    Equiv.swap 182 183 *
    Equiv.swap 189 190

theorem sign : perm.sign = 1 := by
  simp only [perm,map_mul]
  rw [Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  simp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem perm_spec : ∀ i : Fin 195, (perm i).val = digit 8 rowNumbers i.val := by decide +kernel

theorem determinant : (hasse k true data 195).det = 13 := by
  rw [asMatrix_eq k bounds read]
  have h := asMatrix_det k (by decide : 195 ≤ 195) shape multiplication perm perm_spec
  rw [sign,upper_det] at h
  norm_num at h
  exact h

theorem trace : (hasse k true data 195).trace = 8 := by
  rw [asMatrix_eq k bounds read,asMatrix_trace,diagonalSum]
  norm_num

end Table4

end Septic.HasseWitt
