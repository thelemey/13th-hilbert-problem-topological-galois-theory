import Septic.HasseQuadraticPlace
import Septic.HasseGaussTriple

/-! Записка 55. §6. Специализация над заданным полем констант без предварительного выбора места. -/
namespace Septic.HasseWitt
open IntermediateField
open scoped IntermediateField
variable {K M F : Type} [Field K] [CharZero K] [Field M] [Field F] [Algebra K M] [Algebra F M]
    {a b c : M} {r : K}

theorem pair_specialization [IsAlgClosed F] (hr : r^2 = 21)
    (hi : AlgebraicIndependent K ![a,b,c])
    (hf : ∀ s : F, IsAlgebraic K⟮b-a,c-a^6⟯ (algebraMap F M s)) :
    ∃ (V : ValuationSubring M) (t : Resid V),
      CharP (Resid V) 17 ∧ Reduces V (algebraMap K M ((3+2*r)/9)) 14 ∧
      Reduces V a t ∧ Reduces V b t ∧ Reduces V c (t^6) ∧
      IsAlgClosed (residueOf F V) ∧ Transcendental (residueOf F V) t ∧
      BaseResidue F⟮a⟯ (residueOf F V)⟮t⟯ V ∧ BaseLifts F⟮a⟯ (residueOf F V)⟮t⟯ V := by
  obtain ⟨W,hW,_,hl,hz⟩ := quadratic_place hr
  exact pair_place hi hf hl (by norm_num : (17:K) ≠ 0) hz

end Septic.HasseWitt
