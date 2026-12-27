import Septic.FiniteFiber

/-! Записка 45. Нулевые вклады в обе суммы вне диагонали. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {y t : Label → M} {p q s : M}

theorem BranchFiber.odd_zero (h : BranchFiber y t p q s) (hv : SeparatedValues v t)
    (hd : diagonalOrder v p q = 0) : oddCount v t p = 0 := by
  apply sum_eq_zero
  intro i _
  by_contra hn
  have he := h.odd_coincidence hv i (by omega)
  unfold diagonalOrder at hd
  omega

namespace FiniteFiber
variable (h : FiniteFiber v y t p q s)
include h

theorem off_diag (hd : diagonalOrder v p q = 0) (T : LabelSet 3) :
    tripleOrder v t (fiberVector y t q) T = 0 := by
  obtain ⟨u,z,hu,ht,hw⟩ := h.residues
  have hp : v (p-q) = 1 := by
    refine le_antisymm (v.map_sub_le h.left_le h.right_le) (le_of_not_gt fun he => ?_)
    rw [h.diag] at hd
    exact (lt_irrefl _) (hd ▸ ((order_pos _ (sub_ne_zero.mpr h.distinct)).mpr he) : (0:ℤ) < 0)
  rw [tripleOrder,h.minimum,sub_zero]
  let f := triLabels T
  apply order_of_unit
  exact sign_off_diagonal (ht (f 0)) (ht (f 1)) (ht (f 2)) (hw (f 0)) (hw (f 1)) (hw (f 2))
    (hu.ne (f.injective.ne (by decide))) (hu.ne (f.injective.ne (by decide)))
    (hu.ne (f.injective.ne (by decide)))
    (h.seven_squares (f 0)) (h.seven_squares (f 1)) (h.seven_squares (f 2)) h.unit hp

theorem weight_zero (hd : diagonalOrder v p q = 0) :
    tripleWeight v t (fiberVector y t q) = 0 :=
  sum_eq_zero (fun T _ => h.off_diag hd T)

end FiniteFiber
end Septic
