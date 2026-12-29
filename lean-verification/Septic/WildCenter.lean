import Septic.WildScale
import Septic.HasseRatioTheorem

/-! Записка 56. §4. Единый выбор продолжения места для всех полей D в случае нулевых остаточных значений пары. -/
namespace Septic.Wild
open HasseWitt HasseWitt.Ratio3 IntermediateField MvPolynomial
open scoped IntermediateField
variable {R : Type} [CommRing R] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [CharZero Ω] [IsAlgClosed K] [IsAlgClosed Ω] {W : ValuationSubring K}
    [CharP (Resid W) 17] {f : R →+* K} {g : R →+* Resid W}
    {a b c : Ω} {U Z : Ratio3 R} {l : K} {x : Label → Ω}
    (hf : ∀ i, Reduces W (f i) (g i)) (hl : Reduces W l 14) (hi : AlgebraicIndependent K ![a,b,c])
    (hx : RootLabels a b c x)

include hf hl hi hx

theorem start_zero (hu : U.Vanishes g) (hz : Z.Vanishes g) (huz : U.Transverse Z g)
    : let e := (algebraMap K Ω).comp f
      ∃ (V : ValuationSubring Ω) (j : Resid W →+* Resid V), ExtendsPlace W V j ∧
        ∀ D : IntermediateField K Ω, D ≤ pairClosure K (U.value e a b c) (Z.value e a b c) →
          Starts D V a b c x l := by
  have h17 := Reduces.ofNat W 17
  rw [Frobenius.seventeen_eq_zero (Resid W)] at h17
  obtain ⟨d,hd,hd',su,sz⟩ := common_scale (by norm_num : (17:K) ≠ 0) h17
    (small_on_curve hf hu.1) (small_on_curve hf hz.1)
  obtain ⟨V,j,t,p,q,hj,ha,hb,hc,hp,hq,he⟩ := shifted_place hi hd hd'
  exact ⟨V,j,hj,fun _ hD => start_at_scale hf hj ha hb hc hp hq hu hz huz su sz he hd hl hx hD⟩

end Septic.Wild
