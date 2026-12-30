import Septic.QuarticMotionSymmetric
import Septic.QuarticMotionInputCoefficients

/-! Записка 62. §5. Исчезновение первого приращения каждого коэффициента семикоренного произведения. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
open MvPolynomial

noncomputable def universalProduct (k : Type) [Field k] : Polynomial (MvPolynomial Label k) :=
  ∏ i : Label, (Polynomial.X - Polynomial.C (MvPolynomial.X i))

theorem product_rename (i j : Label) (n : ℕ) :
    rename (Equiv.swap i j) ((universalProduct k).coeff n) = (universalProduct k).coeff n := by
  let f := (rename (R:=k) (Equiv.swap i j)).toRingHom
  have he : (universalProduct k).map f = universalProduct k := by
    simpa [universalProduct,Polynomial.map_prod,f] using
      Equiv.prod_comp (Equiv.swap i j)
        (fun i => Polynomial.X - Polynomial.C (MvPolynomial.X i : MvPolynomial Label k))
  change f _ = _
  rw [← Polynomial.coeff_map,he]

theorem product_eval (n : ℕ) (X : Label → M) :
    aeval X ((universalProduct k).coeff n) = (sevenPolynomial X).coeff n := by
  let f := (aeval X (R:=k)).toRingHom
  have he : (universalProduct k).map f = sevenPolynomial X := by
    simp [universalProduct,sevenPolynomial,pointsPolynomial,Polynomial.map_prod,f]
  change f _ = _
  rw [← Polynomial.coeff_map,he]

theorem coeff_jet (hr : OverBase V r) (h : ∀ i, Jet r c (X i) (t i) (d i))
    (hb : BlockSums (r ∘ t) d) (n : ℕ) :
    Jet r c ((sevenPolynomial X).coeff n) ((sevenPolynomial t).coeff n) 0 := by
  have hh := symmetric_jet hr h hb ((universalProduct k).coeff n) (fun i j => product_rename i j n)
  have he : eval t ((universalProduct k).coeff n) = (sevenPolynomial t).coeff n := by
    simpa using product_eval (k:=k) n t
  rwa [product_eval,he] at hh

end Septic.QuarticMotion
