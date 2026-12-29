import Septic.HasseGaussTranscendental
import Septic.HasseResidueSubfield
import Mathlib.FieldTheory.AlgebraicClosure

/-! Записка 55. §6. Остаток параметра остаётся трансцендентным при алгебраическом расширении поля констант. -/
namespace Septic.HasseWitt
open Finset IsLocalRing
variable {K M k : Type} [Field K] [Field M] [Field k] [Algebra K M]
    {V : ValuationSubring M} [Algebra k (Resid V)]
    {ι : Type} [Fintype ι] {u : ι → M} {z : ι → Resid V}
open IntermediateField Module Polynomial
open scoped IntermediateField
variable {x : M} {t : Resid V} (h : BaseResidue K k V)
    (hx : Reduces V x t) (ht : Transcendental k t)

open IntermediateField

theorem trans_under_algebraic_image {k L R : Type} [Field k] [Field L] [Field R]
    [Algebra k R] [Algebra L R] {a : R} (ha : Transcendental k a)
    (hi : ∀ b : L, IsAlgebraic k (algebraMap L R b)) : Transcendental L a := by
  let A := algebraicClosure k R
  let j : L →+* A := (algebraMap L R).codRestrict A.toSubring
    (fun b => mem_algebraicClosure_iff.mpr (hi b))
  letI : Algebra L A := j.toAlgebra
  letI : IsScalarTower L A R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Transcendental.of_tower_top L ha.algebraicClosure

variable {F : Type} [Field F] [Algebra K F] [Algebra F M] [IsScalarTower K F M]
    [Algebra.IsAlgebraic K F]

theorem BaseResidue.trans_constants {t : Resid V} (h : BaseResidue K k V)
    (ht : Transcendental k t) : Transcendental (residueOf F V) t := by
  refine trans_under_algebraic_image ht fun b => ?_
  obtain ⟨x,hx⟩ := residueOf.lifts F V b
  exact h.alg_base hx

theorem BaseResidue.constant_field [IsAlgClosed F] {t : Resid V} (h : BaseResidue K k V)
    (ht : Transcendental k t) {x : M} (hx : Reduces V x t) :
    IsAlgClosed (residueOf F V) ∧ Transcendental (residueOf F V) t ∧
    BaseResidue F⟮x⟯ (residueOf F V)⟮t⟯ V ∧ BaseLifts F⟮x⟯ (residueOf F V)⟮t⟯ V := by
  have hh := h.trans_constants (F:=F) ht
  exact ⟨residueOf.closed F V,hh,(residueOf.base F V).gauss hx hh,(residueOf.lifts F V).adjoin hx⟩

end Septic.HasseWitt
