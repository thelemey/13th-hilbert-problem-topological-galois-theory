import Septic.QuarticMatch

/-! Записка 47. Согласованность значений j и μ и всех первых
производных при ненулевых знаменателях в специальном слое. -/
namespace Septic.Diagram
open Polynomial
variable {k M F : Type} [Field k] [Field M] [Field F] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {x y z : M} {X' Y' Z' : Tangent F}

def jInvariant (P : Quartic M) : M := 6912 * invariantI P ^ 3 / jDen P

def muInvariant (P : Quartic M) (x : M) : M := quarticHessian P x ^ 2 / muDen P x

namespace QuarticMatch
variable {P : Quartic M} {Q : Quartic (Tangent F)}

theorem value (h : QuarticMatch V j d P Q) (hx : JetMatch V j d x X') :
    JetMatch V j d (quarticAt P x) (quarticAt Q X') :=
  ((((h 0).add ((h 1).mul hx)).add ((h 2).mul (hx.pow 2))).add
    ((h 3).mul (hx.pow 3))).add ((h 4).mul (hx.pow 4))

theorem deriv (h : QuarticMatch V j d P Q) (hx : JetMatch V j d x X') :
    JetMatch V j d (quarticD P x) (quarticD Q X') :=
  (((h 1).add (((JetMatch.ofNat 2).mul (h 2)).mul hx)).add
    (((JetMatch.ofNat 3).mul (h 3)).mul (hx.pow 2))).add
    (((JetMatch.ofNat 4).mul (h 4)).mul (hx.pow 3))

theorem secondDeriv (h : QuarticMatch V j d P Q) (hx : JetMatch V j d x X') :
    JetMatch V j d (quarticDD P x) (quarticDD Q X') :=
  (((JetMatch.ofNat 2).mul (h 2)).add (((JetMatch.ofNat 6).mul (h 3)).mul hx)).add
    (((JetMatch.ofNat 12).mul (h 4)).mul (hx.pow 2))

theorem mu_den (h : QuarticMatch V j d P Q) (hx : JetMatch V j d x X') :
    JetMatch V j d (muDen P x) (muDen Q X') :=
  h.first.mul ((h.value hx).pow 2)

theorem hessian (h : QuarticMatch V j d P Q) (hx : JetMatch V j d x X') :
    JetMatch V j d (quarticHessian P x) (quarticHessian Q X') :=
  (((JetMatch.ofNat 4).mul (h.value hx)).mul (h.secondDeriv hx)).sub
    ((JetMatch.ofNat 3).mul ((h.deriv hx).pow 2))

theorem j_value (h : QuarticMatch V j d P Q) (hn : (jDen Q).fst ≠ 0)
    (he : Y' * jDen Q = 6912 * invariantI Q ^ 3) : JetMatch V j d (jInvariant P) Y' :=
  ((JetMatch.ofNat 6912).mul (h.first.pow 3)).quotient h.disc hn he

theorem mu_value (h : QuarticMatch V j d P Q) (hx : JetMatch V j d x X')
    (hn : (muDen Q X').fst ≠ 0) (he : Y' * muDen Q X' = quarticHessian Q X' ^ 2) :
    JetMatch V j d (muInvariant P x) Y' :=
  ((h.hessian hx).pow 2).quotient (h.mu_den hx) hn he

end QuarticMatch
end Septic.Diagram
