import Septic.FrobeniusEntries
import Septic.FrobeniusBivectors

/-! Записка 54. §6. Две взаимно обратные формулы между тензорами и кососимметричными матрицами с нулевыми суммами строк. -/
namespace Septic.Frobenius
open Finset Module
open scoped Classical
variable {k : Type} [Field k]
open scoped TensorProduct
variable {E : Type} [AddCommGroup E] [Module k E]
variable [CharP k 17]

theorem reassemble (t : E ⊗[k] V k) : assemble k (entries t) = t := by
  refine tensor_induction (P:=fun t => assemble k (entries t) = t) t ?_ ?_ ?_
  · simp [assemble]
  · intro a u v
    have he : entries (a ⊗ₜ[k] biv u v) =
        fun i j => (u.val i * v.val j - u.val j * v.val i) • a := by
      funext i j
      exact entry_simple i j a u v
    rw [he,assemble_simple]
  · intro x y hx hy
    rw [map_add,assemble_add,hx,hy]

theorem entries_injective : Function.Injective (entries (E:=E) (k:=k)) :=
  Function.LeftInverse.injective (reassemble (k:=k) (E:=E))

omit [Module k E] [CharP k 17] in
theorem Balanced.cols {w : Label → Label → E} (h : Balanced w) (j : Label) :
    ∑ i, w i j = 0 := by
  simp only [h.skew j, sum_neg_distrib,h.rows,neg_zero]

theorem contract_twice {w : Label → Label → E} (h : Balanced w) (i j : Label) :
    ∑ a, ∑ b, ((axis k a).val i * (axis k b).val j) • w a b = w i j := by
  have hh (a : Label) := axis_contract (k:=k) j (w a) (h.rows a)
  simp only [mul_smul,← smul_sum,hh]
  exact axis_contract i (fun a => w a j) (h.cols j)

theorem entries_assemble {w : Label → Label → E} (h : Balanced w) :
    entries (assemble k w) = w := by
  funext i j
  rw [entries_apply,assemble,map_smul,map_sum]
  simp only [map_sum,entry_simple,sub_smul,sum_sub_distrib]
  rw [contract_twice (k:=k) h,contract_twice (k:=k) h,h.skew i j,sub_neg_eq_add,
    ← two_smul k,inv_smul_smul₀ (two_unit k)]

end Septic.Frobenius
