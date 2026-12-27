import Septic.DiagramFitMatch

/-! Записка 47. Согласованность матриц, их определителей
и каждой линейной комбинации. -/
namespace Septic.Diagram
open Polynomial
variable {k M F : Type} [Field k] [Field M] [Field F] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {x y z : M} {X' Y' Z' : Tangent F}
    {U W : Form M} {A B : Form (Tangent F)}

theorem FormMatch.entries (h : FormMatch V j d U A) :
    ∃ L : Form (Tangent V), mapForm (jetMap V.subtype) L = mapForm (recordJet d) U ∧
      mapForm (jetMap (IsLocalRing.residue V)) L = mapForm (jetMap j) A := by
  choose L hl hr using h
  exact ⟨L,funext fun i => funext (hl i),funext fun i => funext (hr i)⟩

theorem FormMatch.det (h : FormMatch V j d U A) :
    JetMatch V j d (determinant U) (determinant A) := by
  obtain ⟨L,hl,hr⟩ := h.entries
  exact ⟨determinant L,by rw [← determinant_map,hl,determinant_map],
    by rw [← determinant_map,hr,determinant_map]⟩

theorem FormMatch.pencil (h : FormMatch V j d U A) (g : FormMatch V j d W B)
    (hx : JetMatch V j d x X') :
    FormMatch V j d (member U W x) (member A B X') :=
  fun i l => (h i l).add (hx.mul (g i l))

theorem FormMatch.transposed (h : FormMatch V j d U A) :
    FormMatch V j d (transpose U) (transpose A) := fun i l => h l i

theorem FormMatch.cross (h : FormMatch V j d U A) (g : FormMatch V j d W B)
    (i l n : Fin 3) : JetMatch V j d (normal (U i) (W l) n) (normal (A i) (B l) n) := by
  fin_cases n
  · exact ((h i 1).mul (g l 2)).sub ((h i 2).mul (g l 1))
  · exact ((h i 2).mul (g l 0)).sub ((h i 0).mul (g l 2))
  · exact ((h i 0).mul (g l 1)).sub ((h i 1).mul (g l 0))

theorem FormMatch.coord (h : FormMatch V j d U A) (i : Fin 3) :
    JetMatch V j d (rowNormal U i) (rowNormal A i) := h.cross h 0 1 i

end Septic.Diagram
