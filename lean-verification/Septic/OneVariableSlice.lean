import Septic.IndependentSpeeds
import Septic.MoveCoordinate

/-! Записка 51. Увеличение поля констант с сохранением одной движущейся функции. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
open IntermediateField
variable {k : Type} [Field k] [Algebra k M] {D : IntermediateField k M}
    {u : Label → M}

open scoped IntermediateField

theorem one_variable [IsAlgClosed M] (hp : Transcendental k p) :
    ∃ E : IntermediateField k M, IsAlgClosed E ∧ Transcendental E p ∧ Algebra.trdeg E M = 1 := by
  obtain ⟨S,hs,hb⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndependent k ((↑) : ({p} : Set M) → M) from
      algebraicIndependent_unique_type_iff.mpr hp)
  let a : S := ⟨p,hs rfl⟩
  let R := ((↑) : S → M) '' ({a}ᶜ : Set S)
  let J := adjoin k R
  let E := (algebraicClosure J M).restrictScalars k
  have ht : Transcendental J p := IntermediateField.transcendental_adjoin_iff.mpr
    (hb.1.transcendental_adjoin (s := ({a}ᶜ : Set S)) (i:=a) (by simp))
  have hu : Transcendental E p := ht.extendScalars (algebraicClosure J M)
  have he : J ≤ E := fun x hx => (algebraicClosure J M).algebraMap_mem (⟨x,hx⟩ : J)
  refine ⟨E,(algebraicClosure.isAlgClosure J M).isAlgClosed,hu,?_⟩
  let H := adjoin k (Set.range ((↑) : S → M))
  have hh : H ≤ E⟮p⟯.restrictScalars k := by
    refine adjoin_le_iff.mpr ?_
    rintro z ⟨j,rfl⟩
    by_cases hj : j = a
    · subst j; exact mem_adjoin_simple_self E p
    have hj' : j.val ∈ J := subset_adjoin k _ ⟨j,hj,rfl⟩
    exact E⟮p⟯.algebraMap_mem (⟨_,he hj'⟩ : E)
  letI : Algebra.IsAlgebraic H M := hb.isAlgebraic_field
  letI : Algebra.IsAlgebraic E⟮p⟯ M := ⟨fun z =>
    IsAlgebraic.tower_top_of_subalgebra_le
      (show H.toSubalgebra ≤ (E⟮p⟯.restrictScalars k).toSubalgebra from hh)
      (show IsAlgebraic H z from Algebra.IsAlgebraic.isAlgebraic z)⟩
  rw [trdeg_algebraic_top E E⟮p⟯ M,trdeg_singleton hu]

end Septic.Parameters
