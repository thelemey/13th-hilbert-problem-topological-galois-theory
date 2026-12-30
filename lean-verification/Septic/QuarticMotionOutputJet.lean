import Septic.QuarticMotionLeading
import Septic.QuarticMotionLimitsOverBase
import Septic.QuarticMotionConjugate

/-! Записка 62. §5. Общий предел и первые приращения всей семёрки значений. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
variable {U W Z : M} {p : Fin 3 → k} {i j : Label}
open Polynomial Motions
variable {b' : Fin 3 → Resid V} {A B Z' : M} {D : Derivation k M M}
    {ρ : constants D →+* Resid V}

noncomputable def outputSlope (r : k →+* Resid V) (t : Label → k) (p : Fin 3 → k)
    (d : Label → Resid V) (b' : Fin 3 → Resid V) :=
  response (r ∘ t) d (r (p 0)) (r (p 1)) (r (p 2)) b'

theorem Limits.common (h : Limits r X U W Z t p) (l : Label) :
    eval (t l) (quartic (p 0) (p 1) (p 2)) = eval (t 0) (quartic (p 0) (p 1) (p 2)) := by
  apply r.injective
  rw [quartic_map,quartic_map,h.equation,eval_sub,eval_sub,eval_C,eval_C,
    show eval (r (t l)) (factor (r ∘ t)) = 0 from factor_zero (r ∘ t) l,
    show eval (r (t 0)) (factor (r ∘ t)) = 0 from factor_zero (r ∘ t) 0]

theorem Limits.outputs (h : Limits r X U W Z t p)
    (hg : ∀ l, Jet r c (X l) (t l) (d l))
    (hf : ∀ l, Jet r c (![U,W,Z] l) (p l) (b' l)) (l : Label) :
    Jet r c (values X (quartic U W Z) l) (eval (t 0) (quartic (p 0) (p 1) (p 2)))
      (outputSlope r t p d b' l) := by
  rw [← h.common l]
  exact formula_eight h.base (hg l) (hf 0) (hf 1) (hf 2)

theorem Limits.nonconstant [CharZero (Resid V)] (h : Limits r X U W Z t p)
    (hd : BlockSums (r ∘ t) d) (hn : d ≠ 0 ∨ b' ≠ 0) :
    ∃ i, outputSlope r t p d b' i ≠ outputSlope r t p d b' 0 :=
  leading_nonconstant h.equation h.four hd hn

end Septic.QuarticMotion
