import Septic.QuarticMotionOutputJet
import Septic.QuarticMotionProjected
import Septic.QuarticMotionSeven

/-! Записка 62. §§5,8. Порядок разности выходов и восстановление проективной семёрки из приращений. -/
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

variable [CharZero k] [CharZero (Resid V)]

theorem Limits.contact (h : Limits r X U W Z t p) (hx : RootLabels A B Z' X)
    (hi : i ≠ j) (ht : t i = t j) (hρ : Preserves D V ρ)
    (hy : Function.Injective (values X (quartic U W Z)))
    (hs : ∀ l, D (normed (values X (quartic U W Z)) 0 1 l) = 0) :
    let y := values X (quartic U W Z)
    ∃ (c : M) (d : Label → Resid V) (b : Fin 3 → Resid V) (e : Resid V),
      c ≠ 0 ∧ e ≠ 0 ∧ Reduces V (c * (y 1 - y 0)) e ∧
      (∀ l, Jet r c (X l) (t l) (d l)) ∧ (∀ l, Jet r c (![U,W,Z] l) (p l) (b l)) ∧
      BlockSums (r ∘ t) d ∧ Jet r c A ((sevenPolynomial t).coeff 3) 0 ∧
      Jet r c B ((sevenPolynomial t).coeff 2) 0 ∧ Jet r c Z' ((sevenPolynomial t).coeff 1) 0 ∧
      Jet r c (delta X) 0 0 ∧
      ∀ l, outputSlope r t p d b l - outputSlope r t p d b 0 =
        e * ρ ⟨normed y 0 1 l,hs l⟩ := by
  obtain ⟨c,d,b,hc,hg,hf,hn⟩ := joint_order hx.inj hi ht h.inputs h.coeffs
  obtain ⟨hd,hA,hB,hC,hδ⟩ := formula_seven h.base hx hg h.nonzero h.four
  obtain ⟨he,hred,hy'⟩ := projected_jet (h.outputs hg hf) hρ hs (hy.ne (by decide))
    (h.nonconstant hd hn)
  exact ⟨c,d,b,_,hc,he,hred,hg,hf,hd,hA,hB,hC,hδ,hy'⟩

end Septic.QuarticMotion
