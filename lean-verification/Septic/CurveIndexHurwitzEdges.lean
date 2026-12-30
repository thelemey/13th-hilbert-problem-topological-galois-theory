import Septic.Triples
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Записка 04. §5. Восстановление двойной транспозиции по двум рёбрам. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {a b c g : Perm Label} {i j u v : Label}

def TwoEdges (a : Perm Label) : Prop := a.support.card = 4 ∧ a*a = 1

theorem TwoEdges.flip (h : TwoEdges a) (i : Label) : a (a i) = i :=
  congrArg (fun p : Perm Label => p i) h.2

theorem TwoEdges.transport (h : TwoEdges a) (g : Perm Label) :
    TwoEdges (g*a*g⁻¹) := by
  constructor
  · rw [← sum_cycleType,cycleType_conj,sum_cycleType,h.1]
  rw [mul_assoc,mul_assoc g a g⁻¹,inv_mul_cancel_left,← mul_assoc, mul_assoc g a a,h.2,mul_one,mul_inv_cancel]

theorem TwoEdges.pair (h : TwoEdges a) (hi : a i = j) (hu : a u = v)
    (hij : i ≠ j) (huv : u ≠ v) (hui : u ≠ i) (huj : u ≠ j) :
    a = swap i j * swap u v := by
  have hj : a j = i := hi ▸ h.flip i
  have hv : a v = u := hu ▸ h.flip u
  have hvi : v ≠ i := fun e => huj (a.injective (hu.trans (e.trans hj.symm)))
  have hvj : v ≠ j := fun e => hui (a.injective (hu.trans (e.trans hi.symm)))
  have he : a.support = {i,j,u,v} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,mem_support,hi,hj,hu,hv,hij,hij.symm,huv,huv.symm]
    rw [h.1]
    simp [hij,hui.symm,hvi.symm,huj.symm,hvj.symm,huv]
  apply Equiv.ext
  intro l
  by_cases hl : l ∈ a.support
  · rw [he] at hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl|rfl <;>
      simp [hi,hj,hu,hv,swap_apply_def,hui,hui.symm,huj,huj.symm,hvi,hvi.symm,hvj,hvj.symm]
  have hx := notMem_support.mp hl
  rw [he] at hl
  simp only [mem_insert,mem_singleton,not_or] at hl
  rw [hx,mul_apply,swap_apply_of_ne_of_ne hl.2.2.1 hl.2.2.2,
    swap_apply_of_ne_of_ne hl.1 hl.2.1]

end Septic.CurveIndex
