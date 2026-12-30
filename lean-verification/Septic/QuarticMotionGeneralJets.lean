import Septic.QuarticMotionBlockSpecialization
import Septic.QuarticMotionBigResponse
import Septic.QuarticMotionContact

/-! Записка 62. §§5,6. Общие проективные приращения в поле вычетов. -/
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

variable [Algebra k (Resid V)] [CharZero k] [CharZero M] [CharZero (Resid V)]

theorem Limits.general_jets (h : Limits (algebraMap k (Resid V)) X U W Z t p)
    (hx : RootLabels A B Z' X) (hi : i ≠ j) (ht : t i = t j)
    (σ : constants D →ₐ[k] Resid V) (hσ : Preserves D V σ.toRingHom)
    (hg : Realizes k (values X (quartic U W Z)))
    (hy : Function.Injective (values X (quartic U W Z)))
    (hr : 2 ≤ affRank k (values X (quartic U W Z)) 0 1)
    (hs : ∀ l, D (normed (values X (quartic U W Z)) 0 1 l) = 0) :
    let r := algebraMap k (Resid V)
    let y := values X (quartic U W Z)
    ∃ (c : M) (d : Label → Resid V) (b : Fin 3 → Resid V) (e : Resid V),
      c ≠ 0 ∧ e ≠ 0 ∧ Reduces V (c * (y 1 - y 0)) e ∧
      (∀ l, Jet r c (X l) (t l) (d l)) ∧ (∀ l, Jet r c (![U,W,Z] l) (p l) (b l)) ∧
      BlockSums (r ∘ t) d ∧ Jet r c A ((sevenPolynomial t).coeff 3) 0 ∧
      Jet r c B ((sevenPolynomial t).coeff 2) 0 ∧ Jet r c Z' ((sevenPolynomial t).coeff 1) 0 ∧
      Jet r c (delta X) 0 0 ∧ Big k b ∧ Big k d := by
  obtain ⟨c,d,b,e,hc,he,hred,hx',hb,hd,hA,hB,hZ,hδ,hl⟩ :=
    h.contact hx hi ht hσ hy hs
  refine ⟨c,d,b,e,hc,he,hred,hx',hb,hd,hA,hB,hZ,hδ,?_⟩
  let a (l : Label) : constants D := ⟨normed (values X (quartic U W Z)) 0 1 l,hs l⟩
  have hh := block_specialization hg hy hr σ (a:=a) (z:=outputSlope (algebraMap k (Resid V)) t p d b)
    rfl he hl h.four
  exact big_response (a:=p 0) (b:=p 1) (c:=p 2) (p:=b) hd rfl hh

end Septic.QuarticMotion
