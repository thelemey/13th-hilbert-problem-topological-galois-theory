import Septic.MotionsJoinedRows
import Septic.MotionsMatrixBertini

/-! Записка 61. §6. Целостность над полем всех коэффициентов при одном совместном условии независимости. -/
namespace Septic.Motions
open MvPolynomial Finset IntermediateField
open scoped Classical
variable {F E M I J : Type} [Field F] [Field E] [Field M] [Algebra F E]
    [Algebra E M] [Algebra F M] [IsScalarTower F E M] {t : I → M}
variable [Fintype I] [Fintype J] {u : J → E} {g : E} {a : I × J → M} {s : I → J}
open scoped TensorProduct

noncomputable def allParameters (F : Type) [Field F] [Algebra F M]
    (a : I × J → M) (t : I → M) (u : J → E) (g : E) :=
  adjoin F (Set.range a ∪ Set.range (cutParameters t (rowFunctions a u) (algebraMap E M g)))

omit [Fintype I] [Algebra F E] [IsScalarTower F E M] in
theorem matrix_field_eq (a : I × J → M) (t : I → M) (u : J → E) (g : E) :
    matrixField F (innerCoeffs E a) t u g = allParameters F a t u g := by
  rw [matrixField,allParameters,inner_parameters,← Set.range_comp]
  rfl

set_option maxHeartbeats 600000 in
theorem joined_domain [IsDomain (E ⊗[F] E)]
    (hi : AlgebraicIndependent F (joinCoordinates (u ∘ s) g))
    (ha : AlgebraicIndependent E (Sum.elim t a))
    (hm : adjoin E (Set.range a ∪ Set.range t) = ⊤) :
    IsDomain (M ⊗[allParameters F a t u g] M) := by
  let L := adjoin E (Set.range a)
  obtain ⟨hb,ht⟩ := AlgebraicIndependent.sumElim_iff.mp ha
  have hh : AlgebraicIndependent E (innerCoeffs E a) := AlgebraicIndependent.of_comp L.val hb
  have hu : AlgebraicIndependent L t := algebraicIndependent_adjoin_iff.mpr ht
  letI : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq (S:=L) fun x => by
    rw [IsScalarTower.algebraMap_apply F E L,← IsScalarTower.algebraMap_apply E L M,
      ← IsScalarTower.algebraMap_apply F E M]
  rw [← matrix_field_eq]
  exact matrix_domain (B:=L) (a:=innerCoeffs E a) hi hh (generate_rows a) hu (generate_slopes hm)

theorem joined_bertini [IsDomain (E ⊗[F] E)]
    (hi : AlgebraicIndependent F (joinCoordinates (u ∘ s) g))
    (ha : AlgebraicIndependent E (Sum.elim t a))
    (hm : adjoin E (Set.range a ∪ Set.range t) = ⊤) :
    algebraicClosure (allParameters F a t u g) M = ⊥ := by
  letI := joined_domain hi ha hm
  exact closed_of_tensor_domain

end Septic.Motions
