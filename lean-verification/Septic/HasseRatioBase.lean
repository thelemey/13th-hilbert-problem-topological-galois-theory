import Septic.HasseRatioSlope
import Septic.HasseGaussScale

/-! Записка 55. §6. Два независимых нормированных вычета и точное поле вычетов F(a). -/
namespace Septic.HasseWitt
open IntermediateField MvPolynomial
open scoped IntermediateField
variable {R : Type} [CommRing R] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {W : ValuationSubring K} {V : ValuationSubring Ω} {j : Resid W →+* Resid V}
    {f : R →+* K} {g : R →+* Resid W} {a b c : Ω} {d : K} {t p q : Resid V}
    (hf : ∀ i, Reduces W (f i) (g i)) (hj : ExtendsPlace W V j)
    (ha : Reduces V a t) (hb : Reduces V b t) (hc : Reduces V c (t^6))
    (hp : Reduces V ((b-a)/algebraMap K Ω d) p)
    (hq : Reduces V ((c-a^6)/algebraMap K Ω d) q)
    {U Z : Ratio3 R} (hu : U.Vanishes g) (hz : Z.Vanishes g)
    (huz : U.Transverse Z g)
    (su : ScaledCoeffs W d (onCurve f U.num)) (sz : ScaledCoeffs W d (onCurve f Z.num))
    (hi : letI := j.toAlgebra; AlgebraicIndependent (Resid W) ![t,p,q])

namespace Ratio3

include hf hj ha hb hc hp hq hu hz huz su sz hi

theorem normalized_pair :
    let F := (algebraMap K Ω).comp f
    ∃ r s, Reduces V (U.value F a b c / algebraMap K Ω d) r ∧
      Reduces V (Z.value F a b c / algebraMap K Ω d) s ∧
      letI := j.toAlgebra
      AlgebraicIndependent (Resid W) ![t,r,s] := by
  letI := j.toAlgebra
  have ht : Transcendental (Resid W) t := hi.transcendental 0
  obtain ⟨r,hr,hr'⟩ := normalized_value hf hj ha hb hc hp hq su (hu.at_parameter ht).2
  obtain ⟨s,hs,hs'⟩ := normalized_value hf hj ha hb hc hp hq sz (hz.at_parameter ht).2
  refine ⟨r,s,hr,hs,?_⟩
  exact independent_change hi (along_mem g t _) (along_mem g t _) (along_mem g t _)
    (along_mem g t _) (along_mem g t _) (along_mem g t _) (huz.at_parameter ht) hr' hs'

theorem transverse_base {F : Type} [Field F] [Algebra F Ω] [IsAlgClosed F] (hd : d ≠ 0)
    (hF : let e := (algebraMap K Ω).comp f
          ∀ z : F, IsAlgebraic K⟮U.value e a b c,Z.value e a b c⟯ (algebraMap F Ω z)) :
    IsAlgClosed (residueOf F V) ∧ Transcendental (residueOf F V) t ∧
      BaseResidue F⟮a⟯ (residueOf F V)⟮t⟯ V ∧ BaseLifts F⟮a⟯ (residueOf F V)⟮t⟯ V := by
  letI := j.toAlgebra
  obtain ⟨r,s,hr,hs,he⟩ := normalized_pair hf hj ha hb hc hp hq hu hz huz su sz hi
  apply BaseResidue.pair_constants (k:=Resid W) hj.base hr hs ha he
  rw [scale_pair K _ _ hd]
  exact hF

end Ratio3

end Septic.HasseWitt
