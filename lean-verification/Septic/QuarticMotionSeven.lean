import Septic.QuarticMotionCoeffJet
import Septic.QuarticMotionDelta
import Septic.QuarticMotionBlockJet

/-! Записка 62. §5. Формула (7) для базы с ориентацией. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}

variable {A B Z : M}

theorem formula_seven [CharZero k] [CharZero (Resid V)] (hr : OverBase V r)
    (hx : RootLabels A B Z X) (h : ∀ i, Jet r c (X i) (t i) (d i))
    (hn : ∀ i, r (t i) ≠ 0) (hc : (univ.image (r ∘ t)).card = 4) :
    BlockSums (r ∘ t) d ∧ Jet r c A ((sevenPolynomial t).coeff 3) 0 ∧
      Jet r c B ((sevenPolynomial t).coeff 2) 0 ∧ Jet r c Z ((sevenPolynomial t).coeff 1) 0 ∧
        Jet r c (delta X) 0 0 := by
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have hb := block_jet hr h hn (septic_hamilton hx) (input_product hx) hc
  have hh (n : ℕ) := coeff_jet hr h hb n
  simp only [septic_product hx] at hh
  have h₃ := hh 3
  have h₂ := hh 2
  have h₁ := hh 1
  norm_num [septic,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,
    Polynomial.coeff_one] at h₃ h₂ h₁
  exact ⟨hb,h₃,h₂,h₁,delta_jet hr h hc⟩

end Septic.QuarticMotion
