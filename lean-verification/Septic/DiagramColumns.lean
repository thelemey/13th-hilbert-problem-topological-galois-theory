import Septic.DiagramParameters
import Septic.AlgebraicTransport

/-! Записка 47. Удобное разделение семи параметров.
Коэффициент A₀₀ отделяет отношения первых двух столбцов. -/
namespace Septic.Diagram
open IntermediateField
open scoped IntermediateField
variable {E M : Type} [Field E] [Field M] [Algebra E M]
    {A B U W : Form M} {x T : Label → M} {z : Row M}

noncomputable def omitParameter (E : Type) [Field E] [Algebra E M]
    (A : Form M) (l : Label) := adjoin E (parameters A '' {i | i ≠ l})

theorem omitted_trans (hi : AlgebraicIndependent E (parameters A)) (l : Label) :
    Transcendental (omitParameter E A l) (parameters A l) :=
  IntermediateField.transcendental_adjoin_iff.mpr (hi.transcendental_adjoin (by simp))

theorem omit_mem (E : Type) [Field E] [Algebra E M] (A : Form M) (l i : Label) (h : i ≠ l) :
    parameters A i ∈ omitParameter E A l :=
  subset_adjoin E _ ⟨i,h,rfl⟩

def ratioAt (A : Form M) (u : M) := specialize A u 1 / specialize A u 0

theorem DiagramAt.second_injective (h : DiagramAt x T A)
    (hi : AlgebraicIndependent E (parameters A))
    (hm : ∀ i, x i ∈ Set.range (algebraMap E M)) (hx : Function.Injective x) :
    Function.Injective (fun i => specialize A (x i) 1) := by
  intro i l he
  by_contra hn
  have hh : A 1 1 + x i + x l = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr (hx.ne hn))
    simp only [specialize,quad,transpose,h.fixed] at he
    linear_combination he
  obtain ⟨u,hu⟩ := hm i
  obtain ⟨v,hv⟩ := hm l
  have hg : parameters A 4 = algebraMap E M (-(u+v)) := by
    rw [map_neg,map_add,hu,hv]
    exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc];exact hh)
  have hc := hi.transcendental 4
  rw [hg] at hc
  exact hc (isAlgebraic_algebraMap _)

theorem column_nonzero (hi : AlgebraicIndependent E (parameters A))
    {u : M} (hm : u ∈ Set.range (algebraMap E M)) : specialize A u 0 ≠ 0 := by
  let D := omitParameter E A 0
  have hu : u ∈ D := by obtain ⟨v,rfl⟩ := hm; exact D.algebraMap_mem v
  have ht := omitted_trans hi 0
  intro he
  apply ht
  apply algebraic_mem_of
  have hh : A 0 0 = -(A 1 0 * u + A 2 0 * u^2) := by
    exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact he)
  change A 0 0 ∈ D
  rw [hh]
  exact D.neg_mem (D.add_mem (D.mul_mem (omit_mem E A 0 1 (by decide)) hu)
    (D.mul_mem (omit_mem E A 0 2 (by decide)) (D.toSubfield.pow_mem hu 2)))

end Septic.Diagram
