import Septic.DiagramFormMatch
import Septic.JetRootMatch

/-! Записка 47. Согласованный подъём любого простого корня
детерминантной кубики вместе с его производными. -/
namespace Septic.Diagram
open Polynomial
variable {k M F : Type} [Field k] [Field M] [Field F] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {x y z : M} {X' Y' Z' : Tangent F}
    {U W : Form M} {A B : Form (Tangent F)}

theorem scalar_lead {R : Type} [CommRing R] [Nontrivial R]
    (P Q : Form (Tangent R)) (h : IsUnit (determinant Q)) :
    IsUnit ((cubic P Q).map (scalarPart R)).leadingCoeff := by
  have hh : IsUnit (determinant (mapForm (scalarPart R) Q)) := by
    rw [determinant_map]
    exact h.map _
  rw [cubic_map,cubic_lead _ _ hh.ne_zero]
  exact hh

theorem FormMatch.lift_branch [IsAlgClosed M] (h : FormMatch V j d U A)
    (g : FormMatch V j d W B) (hl : (determinant B).fst ≠ 0)
    (hs : (cubic A B).eval X' = 0)
    (hn : ((cubic A B).derivative.eval X').fst ≠ 0) :
    ∃ x : M, determinant (member U W x) = 0 ∧ JetMatch V j d x X' := by
  obtain ⟨P,hp,hp'⟩ := h.entries
  obtain ⟨Q,hq,hq'⟩ := g.entries
  have hm : PolynomialMatch V j d (cubic P Q) (cubic U W) (cubic A B) := by
    constructor
    · rw [cubic_map,cubic_map,hp,hq]
    · rw [cubic_map,cubic_map,hp',hq']
  have hu : IsUnit (determinant Q) := by
    refine unit_of_scalar (V := V) (j := j) ?_ hl
    rw [← determinant_map,hq',determinant_map]
  obtain ⟨x,hx,he⟩ := hm.lift_root (scalar_lead P Q hu) hs hn
  exact ⟨x,(cubic_eval _ _ _).symm.trans hx,he⟩

end Septic.Diagram
