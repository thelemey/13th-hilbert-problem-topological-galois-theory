import Septic.DiagramSeven
import Septic.DiagramBranchData
import Septic.DiagramCubic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod

/-! Записка 47. У кубики ровно указанные три корня.
Они простые, их первые производные удовлетворяют уравнению пучка. -/
namespace Septic.Diagram
open Polynomial Finset

theorem full_root_list {K ι : Type} [Field K] [Fintype ι] {p : K[X]} {z : ι → K}
    (hi : Function.Injective z) (hn : p ≠ 0) (hd : p.natDegree = Fintype.card ι)
    (hz : ∀ i, p.eval (z i) = 0) (a : K) :
    p.eval a = 0 ↔ ∃ i, z i = a := by
  classical
  refine ⟨fun ha => ?_,by rintro ⟨i,rfl⟩;exact hz i⟩
  by_contra he
  have hh : a ∉ univ.image z := by simpa using he
  have hs : (insert a (univ.image z)).val ⊆ p.roots := by
    intro w hw
    apply (mem_roots hn).mpr
    rw [mem_val,mem_insert,mem_image] at hw
    rcases hw with rfl|⟨i,_,rfl⟩
    · exact ha
    · exact hz i
  have hc := card_le_degree_of_subset_roots hs
  rw [card_insert_of_notMem hh,card_image_of_injective _ hi,card_univ,hd] at hc
  omega

namespace Sample

def values (A : Form J) : Form F := fun i j => (A i j).fst

theorem branch_equations (i : Fin 3) :
    (cubic leftForm rightForm).eval (branches i) = 0 := by
  rw [cubic_eval,member_eq,det_forms]

theorem root_data : ∀ i,
    determinant (member (values leftForm) (values rightForm) (branches i).fst) = 0 ∧
    slope (member (values leftForm) (values rightForm) (branches i).fst) (values rightForm) ≠ 0 :=
  by decide +kernel

theorem simple_branches (i : Fin 3) :
    (derivative (cubic (values leftForm) (values rightForm))).eval (branches i).fst ≠ 0 := by
  rw [cubic_slope]
  exact (root_data i).2

theorem exactly_three (z : F) :
    determinant (member (values leftForm) (values rightForm) z) = 0 ↔
      ∃ i, (branches i).fst = z := by
  have hd := cubic_degree (values leftForm) (values rightForm) (by decide +kernel)
  rw [← cubic_eval]
  apply full_root_list (fun i j he => Classical.byContradiction fun hn => distinct_branches i j hn he)
  · intro hn
    simp [hn] at hd
  · exact hd
  · intro i
    rw [cubic_eval]
    exact (root_data i).1

end Sample
end Septic.Diagram
