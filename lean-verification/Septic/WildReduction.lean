import Septic.WildIrreducible
import Septic.HasseRestrictPlace
import Septic.HasseResidueDegree

/-! Записка 56. §4. Продолжение места любого ранга и редукция выбранной ветви. -/
namespace Septic.Wild
open Finset Module Polynomial IntermediateField HasseWitt IsLocalRing
open scoped Classical IntermediateField
variable {M N : Type} [Field M] [Field N] [Algebra M N]
    {V : ValuationSubring M} {W : ValuationSubring N}
    {b : M} {y : N} {u : Resid V} {z : Resid W}

theorem extend_ring (N : Type) [Field N] [Algebra M N] (V : ValuationSubring M) :
    ∃ (W : ValuationSubring N) (j : Resid V →+* Resid W), ExtendsPlace V W j := by
  let g := (algebraMap M N).comp V.subtype
  obtain ⟨W,j,_,hj⟩ := factor_place g
    ((algebraMap M N).injective.comp (show Function.Injective V.subtype from Subtype.val_injective))
    (IsLocalRing.residue V) residue_surjective
  exact ⟨W,j,hj⟩

theorem reduce_step {a : N} {v : Resid W} (ha : Reduces W a v) (hy : y^17-y = a) :
    ∃ z, Reduces W y z ∧ z^17-z = v := by
  obtain ⟨A,rfl,rfl⟩ := ha
  have hm : (stepPoly A).Monic := by
    apply (show Function.Injective W.subtype from Subtype.val_injective).monic_map_iff.mpr
    rw [step_map]
    exact step_monic _
  have hi : IsIntegral W y := by
    refine ⟨stepPoly A,hm,?_⟩
    rw [← eval_map,step_map]
    simpa [stepPoly,sub_eq_zero] using hy
  obtain ⟨Y,hY⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have he : Y^17-Y = A := by
    apply (show Function.Injective W.subtype from Subtype.val_injective)
    rw [map_sub,map_pow]
    change (algebraMap W N Y)^17-algebraMap W N Y = _
    rwa [hY]
  exact ⟨IsLocalRing.residue W Y,⟨Y,hY,rfl⟩,by rw [← map_pow,← map_sub,he]⟩

theorem step_finite (hy : y^17-y = algebraMap M N b) (hg : M⟮y⟯ = ⊤) :
    FiniteDimensional M N := by
  have hf := adjoin.finiteDimensional (step_integral hy)
  rw [hg] at hf
  exact FiniteDimensional.of_finrank_pos (by rw [← IntermediateField.finrank_top'];exact finrank_pos)

end Septic.Wild
