import Septic.DiagramFormMatch
import Septic.DiagramQuartic

/-! Записка 47. Сопоставление коэффициентов дискриминанта
по второй переменной и двух инвариантов бинарной квартики. -/
namespace Septic.Diagram
open Polynomial
variable {k M F : Type} [Field k] [Field M] [Field F] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {x y z : M} {X' Y' Z' : Tangent F}
    {U W : Form M} {A B : Form (Tangent F)}

def QuarticMatch (V : ValuationSubring M) (j : F →+* Resid V)
    (d : Fin 3 → Derivation k M M) (P : Quartic M) (Q : Quartic (Tangent F)) : Prop :=
  ∀ i, JetMatch V j d (P i) (Q i)

theorem FormMatch.convolve (h : FormMatch V j d U A) (i l : Fin 3) :
    QuarticMatch V j d (convolution (U i) (U l)) (convolution (A i) (A l)) := by
  intro n
  have m (a b) := (h i a).mul (h l b)
  fin_cases n
  · exact m 0 0
  · exact (m 0 1).add (m 1 0)
  · exact ((m 0 2).add (m 1 1)).add (m 2 0)
  · exact (m 1 2).add (m 2 1)
  · exact m 2 2

theorem FormMatch.quartic (h : FormMatch V j d U A) :
    QuarticMatch V j d (branchQuartic U) (branchQuartic A) :=
  fun i => (h.transposed.convolve 1 1 i).sub
    ((JetMatch.ofNat 4).mul (h.transposed.convolve 0 2 i))

namespace QuarticMatch
variable {P : Quartic M} {Q : Quartic (Tangent F)}

theorem first (h : QuarticMatch V j d P Q) :
    JetMatch V j d (invariantI P) (invariantI Q) :=
  ((((JetMatch.ofNat 12).mul (h 0)).mul (h 4)).sub
    (((JetMatch.ofNat 3).mul (h 1)).mul (h 3))).add ((h 2).pow 2)

theorem second (h : QuarticMatch V j d P Q) :
    JetMatch V j d (invariantJ P) (invariantJ Q) := by
  have h₁ := (((JetMatch.ofNat 72).mul (h 0)).mul (h 2)).mul (h 4)
  have h₂ := (((JetMatch.ofNat 9).mul (h 1)).mul (h 2)).mul (h 3)
  have h₃ := ((JetMatch.ofNat 27).mul (h 0)).mul ((h 3).pow 2)
  have h₄ := ((JetMatch.ofNat 27).mul ((h 1).pow 2)).mul (h 4)
  exact ((((h₁.add h₂).sub h₃).sub h₄).sub ((JetMatch.ofNat 2).mul ((h 2).pow 3)))

theorem disc (h : QuarticMatch V j d P Q) : JetMatch V j d (jDen P) (jDen Q) :=
  ((JetMatch.ofNat 4).mul (h.first.pow 3)).sub (h.second.pow 2)

end QuarticMatch
end Septic.Diagram
