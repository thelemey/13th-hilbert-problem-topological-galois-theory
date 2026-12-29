import Septic.HassePolynomialRows
import Septic.HasseRatioTheorem

/-! Записка 55. §§1, 7. Достаточность редукции многочленов к b − a, c − a⁶. -/
namespace Septic.HasseWitt
open IntermediateField MvPolynomial
open scoped IntermediateField
variable {R : Type} [CommRing R] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [CharZero Ω] [IsAlgClosed K] [IsAlgClosed Ω] {W : ValuationSubring K}
    [CharP (Resid W) 17] {f : R →+* K} {g : R →+* Resid W}
    {a b c : Ω} {P Q : Tri R} {l : K} {x : Label → Ω} {D : IntermediateField K Ω}
    (hf : ∀ i, Reduces W (f i) (g i)) (hl : Reduces W l 14) (hi : AlgebraicIndependent K ![a,b,c])
    (hx : RootLabels a b c x)

include hf hl hi hx

theorem polynomial_conclusion
    (hp : MvPolynomial.map g P = X 1 - X 0) (hq : MvPolynomial.map g Q = X 2 - X 0^6)
    (hD : let e := atThree ((algebraMap K Ω).comp f) a b c
          D ≤ pairClosure K (e P) (e Q)) :
    Conclusion a b c x (orientedBase K a b c x ⊔ D) (algebraMap K Ω l) := by
  obtain ⟨hu,hz,huz⟩ := polynomial_rows hp hq
  apply Ratio3.transverse_zero hf hl hi hx hu hz huz
  dsimp only
  rw [polyRatio_value,polyRatio_value]
  exact hD

end Septic.HasseWitt
