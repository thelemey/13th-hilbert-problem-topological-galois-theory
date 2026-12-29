import Septic.HasseRatioConclusion
import Septic.HasseGaussTriple

/-! Записка 55. §6. Теорема 4 при нулевых остаточных значениях двух рациональных аргументов. -/
namespace Septic.HasseWitt
open IntermediateField MvPolynomial
open scoped IntermediateField
variable {R : Type} [CommRing R] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [CharZero Ω] [IsAlgClosed K] [IsAlgClosed Ω] {W : ValuationSubring K}
    [CharP (Resid W) 17] {f : R →+* K} {g : R →+* Resid W}
    {a b c : Ω} {U Z : Ratio3 R} {l : K} {x : Label → Ω} {D : IntermediateField K Ω}
    (hf : ∀ i, Reduces W (f i) (g i)) (hl : Reduces W l 14) (hi : AlgebraicIndependent K ![a,b,c])
    (hx : RootLabels a b c x)

namespace Ratio3

include hf hl hi hx

theorem transverse_zero (hu : U.Vanishes g) (hz : Z.Vanishes g) (huz : U.Transverse Z g)
    (hD : let e := (algebraMap K Ω).comp f
          D ≤ pairClosure K (U.value e a b c) (Z.value e a b c)) :
    Conclusion a b c x (orientedBase K a b c x ⊔ D) (algebraMap K Ω l) := by
  have h17 := Reduces.ofNat W 17
  rw [Frobenius.seventeen_eq_zero (Resid W)] at h17
  obtain ⟨d,hd,hd',su,sz⟩ := common_scale (by norm_num : (17:K) ≠ 0) h17
    (small_on_curve hf hu.1) (small_on_curve hf hz.1)
  obtain ⟨V,j,t,p,q,hj,ha,hb,hc,hp,hq,he⟩ := shifted_place hi hd hd'
  exact conclusion_at_scale hf hj ha hb hc hp hq hu hz huz su sz he hd hl hx hD

end Ratio3

end Septic.HasseWitt
