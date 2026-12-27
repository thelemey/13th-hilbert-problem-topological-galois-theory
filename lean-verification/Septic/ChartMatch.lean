import Septic.ResultantMatch
import Septic.JacobianReduction

/-! Записка 47. Аффинная карта пространства пучков,
ненулевая нормаль и попарная различность значений. -/
namespace Septic.Diagram
open Polynomial
variable {k M F : Type} [Field k] [Field M] [Field F] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {x y z : M} {X' Y' Z' : Tangent F}
    {U W : Form M} {A B : Form (Tangent F)}

def chart (U : Form M) (i : Fin 2) := rowNormal U i.castSucc / rowNormal U 2

def kernelVector (d : Fin 3 → Derivation k M M) (U : Form M) :=
  normal (gradientRow d (chart U 0)) (gradientRow d (chart U 1))

def GoodChart (U : Form M) : Prop :=
  rowNormal U 2 ≠ 0 ∧ rowNormal U 1 ^ 2 - rowNormal U 0 * rowNormal U 2 ≠ 0

def separatesPair {R : Type} [CommRing R] (A : Form R) (x y : R) :=
  quad (A 0) x * quad (A 1) y - quad (A 0) y * quad (A 1) x

theorem FormMatch.separates (h : FormMatch V j d U A)
    (hx : JetMatch V j d x X') (hy : JetMatch V j d y Y')
    (hn : (separatesPair A X' Y').fst ≠ 0) : separatesPair U x y ≠ 0 :=
  (((h.at_quad hx 0).mul (h.at_quad hy 1)).sub
    ((h.at_quad hy 0).mul (h.at_quad hx 1))).ne_zero hn

theorem FormMatch.chart_data (h : FormMatch V j d U A) {r : Fin 2 → Tangent F}
    (hn : (rowNormal A 2).fst ≠ 0 ∧
      (rowNormal A 1 ^ 2 - rowNormal A 0 * rowNormal A 2).fst ≠ 0 ∧
      ∀ i : Fin 2, r i * rowNormal A 2 = rowNormal A i.castSucc) :
    GoodChart U ∧ (∀ i, JetMatch V j d (chart U i) (r i)) ∧
      RowReduces V j (kernelVector d U) (normal (r 0).snd (r 1).snd) := by
  have he (i : Fin 2) : JetMatch V j d (chart U i) (r i) :=
    (h.coord i.castSucc).quotient (h.coord 2) hn.1 (hn.2.2 i)
  exact ⟨⟨(h.coord 2).ne_zero hn.1,
    (((h.coord 1).pow 2).sub ((h.coord 0).mul (h.coord 2))).ne_zero hn.2.1⟩,
    he,(he 0).gradient.normal (he 1).gradient⟩

end Septic.Diagram
