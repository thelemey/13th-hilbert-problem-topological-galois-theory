import Septic.BranchPresentation
import Septic.PencilDescent

/-! Записка 47. Представители над полем каждой матрицы.
Для разметки не нужно выбирать две критические точки правой стрелки. -/
namespace Septic.Diagram
open IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E : IntermediateField k Ω}
    {x t : Label → Ω} {U W : Form Ω} {z : Row Ω}
variable {A : Form Ω} {B : Presentation Ω}

def basePresentation (A : Form Ω) : Presentation Ω :=
  ⟨fun i => (A i 0,A i 1),![(0,1),(-1,0),(chart A 1,-chart A 0)]⟩

def Presentation.Over (B : Presentation Ω) (E : IntermediateField k Ω) : Prop :=
  ∀ i, (B.l i).1 ∈ E ∧ (B.l i).2 ∈ E ∧ (B.r i).1 ∈ E ∧ (B.r i).2 ∈ E

theorem DiagramAt.base_matrix (h : DiagramAt x t A) : (basePresentation A).matrix = A := by
  funext i j
  fin_cases j <;> simp [Presentation.matrix,basePresentation,area]
  rw [h.last]
  ring

theorem DiagramAt.base_through (h : DiagramAt x t A) : (basePresentation A).Through x t := by
  apply h.through
  rw [h.base_matrix]
  exact ⟨1,one_ne_zero,fun _ _ => (one_mul _).symm⟩

theorem base_over (hm : ∀ i j, A i j ∈ E) : (basePresentation A).Over E := by
  have hn (i) : rowNormal A i ∈ E := by
    fin_cases i <;> simp [rowNormal,normal] <;> exact E.sub_mem
      (E.mul_mem (hm _ _) (hm _ _)) (E.mul_mem (hm _ _) (hm _ _))
  have hc (i) : chart A i ∈ E := E.div_mem (hn _) (hn _)
  intro i
  refine ⟨hm i 0,hm i 1,?_⟩
  fin_cases i
  · exact ⟨E.zero_mem,E.one_mem⟩
  · exact ⟨E.neg_mem E.one_mem,E.zero_mem⟩
  · exact ⟨hc 1,E.neg_mem (hc 0)⟩

theorem RegularPencil.over_labels [IsGalois E Ω] (h : RegularPencil x t U W z)
    (hc : ConjugatePairs E x t) (i) :
    (basePresentation (member U W (z i))).Over (adjoin E (Set.range z)) := by
  obtain ⟨hu,hw,_⟩ := h.descend hc
  let D := adjoin E (Set.range z)
  have he {v : Ω} (hv : v ∈ E) : v ∈ D := D.algebraMap_mem (⟨v,hv⟩ : E)
  exact base_over (fun m n => D.add_mem (he (hu m n)) (D.mul_mem
    (subset_adjoin E _ (Set.mem_range_self i)) (he (hw m n))))

end Septic.Diagram
