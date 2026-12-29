import Septic.HasseGaussRestriction
import Septic.HasseResidueConstants
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Записка 55. §6. Два независимых остатка задают поле вычетов пары. Третий параметр свободен и после алгебраического расширения поля пары. -/
namespace Septic.HasseWitt
open IntermediateField IsLocalRing
open scoped IntermediateField
variable {K M k : Type} [Field K] [Field M] [Field k] [Algebra K M]
    {V : ValuationSubring M} [Algebra k (Resid V)]
    {u v x : M} {p q t : Resid V}

theorem BaseResidue.pair (h : BaseResidue K k V)
    (hu : Reduces V u p) (hv : Reduces V v q) (hp : Transcendental k p)
    (hq : Transcendental k⟮p⟯ q) : BaseResidue K⟮u,v⟯ k⟮p,q⟯ V := by
  have he := (h.gauss hu hp).gauss hv hq
  change BaseResidue (K⟮u⟯⟮v⟯.restrictScalars K) (k⟮p⟯⟮q⟯.restrictScalars k) V at he
  rw [adjoin_adjoin_left,adjoin_adjoin_left,Set.singleton_union,Set.singleton_union] at he
  exact he

theorem three_residues {R : Type} [Field R] [Algebra k R]
    {z : Fin 3 → R} (hi : AlgebraicIndependent k z) :
    Transcendental k (z 1) ∧ Transcendental k⟮z 1⟯ (z 2) ∧
      Transcendental k⟮z 1,z 2⟯ (z 0) := by
  refine ⟨hi.transcendental 1,?_,?_⟩
  · have hh := hi.transcendental_adjoin (s:={1}) (i:=2) (by simp)
    rw [Set.image_singleton] at hh
    exact IntermediateField.transcendental_adjoin_iff.mpr hh
  have hh := hi.transcendental_adjoin (s:={1,2}) (i:=0) (by simp)
  rw [Set.image_insert_eq,Set.image_singleton] at hh
  exact IntermediateField.transcendental_adjoin_iff.mpr hh

theorem BaseResidue.pair_constants {F : Type} [Field F] [Algebra F M] [IsAlgClosed F]
    (h : BaseResidue K k V) (hu : Reduces V u p) (hv : Reduces V v q)
    (hx : Reduces V x t) (hi : AlgebraicIndependent k ![t,p,q])
    (hf : ∀ a : F, IsAlgebraic K⟮u,v⟯ (algebraMap F M a)) :
    IsAlgClosed (residueOf F V) ∧ Transcendental (residueOf F V) t ∧
    BaseResidue F⟮x⟯ (residueOf F V)⟮t⟯ V ∧ BaseLifts F⟮x⟯ (residueOf F V)⟮t⟯ V := by
  obtain ⟨hp,hq,ht⟩ := three_residues hi
  have hb : BaseResidue K⟮u,v⟯ k⟮p,q⟯ V := h.pair hu hv hp hq
  have hh : Transcendental (residueOf F V) t := by
    refine trans_under_algebraic_image (show Transcendental k⟮p,q⟯ t from ht) fun b => ?_
    obtain ⟨a,ha⟩ := residueOf.lifts F V b
    exact hb.algebraic ha (hf a)
  exact ⟨residueOf.closed F V,hh,(residueOf.base F V).gauss hx hh,(residueOf.lifts F V).adjoin hx⟩

end Septic.HasseWitt
