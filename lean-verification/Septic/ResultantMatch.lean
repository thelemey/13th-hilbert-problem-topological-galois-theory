import Septic.DiagramFormMatch

/-! Записка 47. Сопоставление двух старших коэффициентов
результанта и производных абсциссы восьмой точки. -/
namespace Septic.Diagram
open Polynomial
variable {k M F : Type} [Field k] [Field M] [Field F] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {x y z : M} {X' Y' Z' : Tangent F}
    {U W : Form M} {A B : Form (Tangent F)}

def residualX (U W : Form M) : M := (0 - nextResultant U W) / baseResultant U W

theorem FormMatch.base (h : FormMatch V j d U A) (g : FormMatch V j d W B) :
    JetMatch V j d (baseResultant U W) (baseResultant A B) :=
  ((h.cross g 2 2 1).pow 2).sub ((h.cross g 2 2 0).mul (h.cross g 2 2 2))

theorem FormMatch.next (h : FormMatch V j d U A) (g : FormMatch V j d W B) :
    JetMatch V j d (nextResultant U W) (nextResultant A B) := by
  have n := h.cross g 2 2
  have m (i) := (h.cross g 1 2 i).add (h.cross g 2 1 i)
  exact ((((JetMatch.ofNat 2).mul (n 1)).mul (m 1)).sub ((n 0).mul (m 2))).sub
    ((n 2).mul (m 0))

theorem FormMatch.eighth (h : FormMatch V j d U A) (g : FormMatch V j d W B)
    (hn : (baseResultant A B).fst ≠ 0)
    (he : X' * baseResultant A B + nextResultant A B = 0) :
    JetMatch V j d (residualX U W) X' :=
  (JetMatch.zero.sub (h.next g)).quotient (h.base g) hn (eq_sub_iff_add_eq.mpr he)

theorem FormMatch.at_quad (h : FormMatch V j d U A) (hx : JetMatch V j d x X') (i : Fin 3) :
    JetMatch V j d (quad (U i) x) (quad (A i) X') :=
  ((h i 0).add ((h i 1).mul hx)).add ((h i 2).mul (hx.pow 2))

end Septic.Diagram
