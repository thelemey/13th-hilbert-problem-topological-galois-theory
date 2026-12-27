import Septic.JetRootMatch
import Septic.DiagramPlace

/-! Записка 47. Сопоставление производных по уравнению септики. -/
namespace Septic.Diagram
open Polynomial
variable {k M F : Type} [Field k] [Field M] [Field F] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {x y z : M} {X' Y' Z' : Tangent F}

noncomputable def septicOver {R : Type} [CommRing R] (a b c : R) : Polynomial R :=
  X^7 + C a * X^3 + C b * X^2 + C c * X + 1

theorem septicOver_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (a b c : R) :
    (septicOver a b c).map φ = septicOver (φ a) (φ b) (φ c) := by
  simp [septicOver]

theorem septicOver_eval {R : Type} [CommRing R] (a b c u : R) :
    (septicOver a b c).eval u = u^7 + a*u^3 + b*u^2 + c*u + 1 := by
  simp [septicOver]

theorem septicOver_slope {R : Type} [CommRing R] (a b c u : R) :
    (septicOver a b c).derivative.eval u = 7*u^6 + 3*a*u^2 + 2*b*u + c := by
  simp [septicOver,derivative_mul,derivative_pow]
  ring

theorem match_septic {a b c : M} {A B C : Tangent F}
    (ha : JetMatch V j d a A) (hb : JetMatch V j d b B) (hc : JetMatch V j d c C)
    (hx : f a b c x = 0) (hs : X'^7 + A*X'^3 + B*X'^2 + C*X' + 1 = 0)
    (hn : (7*X'^6 + 3*A*X'^2 + 2*B*X' + C).fst ≠ 0)
    (he : Reduces V x (j X'.fst)) : JetMatch V j d x X' := by
  obtain ⟨u,hu,hu'⟩ := ha
  obtain ⟨v,hv,hv'⟩ := hb
  obtain ⟨w,hw,hw'⟩ := hc
  have hp : PolynomialMatch V j d (septicOver u v w) (septicOver a b c) (septicOver A B C) := by
    constructor
    · rw [septicOver_map,septicOver_map,hu,hv,hw]
    · rw [septicOver_map,septicOver_map,hu',hv',hw']
  exact hp.at_root ((septicOver_eval _ _ _ _).trans hx) ((septicOver_eval _ _ _ _).trans hs)
    (by rwa [septicOver_slope]) he

end Septic.Diagram
