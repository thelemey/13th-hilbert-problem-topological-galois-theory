import Septic.ContactSum
import Septic.ContactValues
import Septic.CurveSupport

/-! Записка 51. Сумма по местам и всем упорядоченным парам. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}

theorem ordered_pairs (u : Label → ℤ) :
    (∑ i, ∑ j ∈ univ.erase i, (u i + u j)) = 12 * ∑ i, u i := by
  have he (i) : ∑ j ∈ univ.erase i, (u i + u j) = 5 * u i + ∑ j, u j := by
    rw [sum_add_distrib,sum_const,card_erase_of_mem (mem_univ i),card_univ,
      show Fintype.card Label = 7 by decide]
    have hh := add_sum_erase univ u (mem_univ i)
    norm_num
    omega
  simp only [he,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,show Fintype.card Label = 7 by decide]
  omega

variable {S : Finset (Valuation M ℤᵐ⁰)}

theorem total_sum (h : ∀ i j, ∑ v ∈ S, placeOrder v (t i - t j) = 0) :
    ∑ v ∈ S, total (contact v t) =
      12 * ∑ i, ∑ v ∈ S, (poleOrder v (t i) : ℤ) := by
  rw [← ordered_pairs (fun i => ∑ v ∈ S, (poleOrder v (t i) : ℤ))]
  unfold total
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [contact,diagonalOrder,sum_add_distrib,h,zero_add]

end Septic.Parameters
