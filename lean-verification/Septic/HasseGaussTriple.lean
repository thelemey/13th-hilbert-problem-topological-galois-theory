import Septic.HasseGaussScale
import Septic.HasseGaussChange

/-! Записка 55. §6. Специализация (a,b,c) к (t,t,t⁶) с независимыми поперечными вычетами над выбранным местом констант. -/
namespace Septic.HasseWitt
open IntermediateField
open scoped IntermediateField
variable {K M F : Type} [Field K] [Field M] [Field F] [Algebra K M] [Algebra F M]
    {a b c : M} {d l : K} {W : ValuationSubring K}

theorem shifted_place (hi : AlgebraicIndependent K ![a,b,c])
    (hd : d ≠ 0) (hd' : Reduces W d 0) :
    ∃ (V : ValuationSubring M) (j : Resid W →+* Resid V) (t p q : Resid V),
      ExtendsPlace W V j ∧ Reduces V a t ∧ Reduces V b t ∧ Reduces V c (t^6) ∧
      Reduces V ((b-a)/algebraMap K M d) p ∧ Reduces V ((c-a^6)/algebraMap K M d) q ∧
      letI := j.toAlgebra
      AlgebraicIndependent (Resid W) ![t,p,q] := by
  obtain ⟨V,j,y,hj,hy,he⟩ := gauss_place W (shifted_independent hi hd)
  have ha : Reduces V a (y 0) := hy 0
  have hb : Reduces V ((b-a)/algebraMap K M d) (y 1) := hy 1
  have hc : Reduces V ((c-a^6)/algebraMap K M d) (y 2) := hy 2
  have hz := hj.map hd'
  rw [map_zero] at hz
  refine ⟨V,j,y 0,y 1,y 2,hj,ha,reduce_offset hd hz ha hb,
    reduce_offset hd hz (ha.pow 6) hc,hb,hc,?_⟩
  letI := j.toAlgebra
  have hh : ![y 0,y 1,y 2] = y := by funext i;fin_cases i <;> rfl
  change AlgebraicIndependent (Resid W) ![y 0,y 1,y 2]
  rw [hh]
  exact he

theorem pair_place [IsAlgClosed F] [CharP (Resid W) 17] (hi : AlgebraicIndependent K ![a,b,c])
    (hf : ∀ s : F, IsAlgebraic K⟮b-a,c-a^6⟯ (algebraMap F M s))
    (hl : Reduces W l 14) (hd : d ≠ 0) (hd' : Reduces W d 0) :
    ∃ (V : ValuationSubring M) (t : Resid V),
      CharP (Resid V) 17 ∧ Reduces V (algebraMap K M l) 14 ∧
      Reduces V a t ∧ Reduces V b t ∧ Reduces V c (t^6) ∧
      IsAlgClosed (residueOf F V) ∧ Transcendental (residueOf F V) t ∧
      BaseResidue F⟮a⟯ (residueOf F V)⟮t⟯ V ∧ BaseLifts F⟮a⟯ (residueOf F V)⟮t⟯ V := by
  obtain ⟨V,j,t,p,q,hj,ha,hb,hc,hp,hq,he⟩ := shifted_place hi hd hd'
  letI := j.toAlgebra
  have hr := hj.map hl
  rw [map_ofNat] at hr
  refine ⟨V,t,charP_of_injective_algebraMap' (Resid W) (Resid V) 17,hr,ha,hb,hc,?_⟩
  apply BaseResidue.pair_constants (k:=Resid W) hj.base hp hq ha he
  rw [scale_pair K _ _ hd]
  exact hf

end Septic.HasseWitt
