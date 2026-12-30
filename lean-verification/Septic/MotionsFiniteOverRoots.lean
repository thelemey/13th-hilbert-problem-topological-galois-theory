import Septic.MotionsMatrixBase
import Septic.MotionsBaseChangePoint

/-! Записка 61. §6. Конечность поля координат над исходным полем корней при матрице из констант. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField
variable {L k E M I J : Type} [Field L] [Field k] [Field E] [Field M]
    [Algebra L E] [Algebra k E] [Algebra L M] [Algebra k M] [Algebra E M]
    [IsScalarTower k E M] [IsScalarTower L E M]
    {A : I × J → k} {z : I → M}

theorem cutBase_to_roots (L E : Type) [Field L] [Field E] [Algebra L E]
    [Algebra k E] [Algebra L M] [Algebra E M]
    [IsScalarTower k E M] [IsScalarTower L E M] (A : I × J → k) :
    let D := cutBase L (algebraMap k M ∘ A)
    ∃ r : D →+* E, ∀ b : D, algebraMap E M (r b) = b.val := by
  intro D
  let f := IsScalarTower.toAlgHom L E M
  have he : D ≤ f.fieldRange := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨algebraMap k E (A i),(IsScalarTower.algebraMap_apply k E M (A i)).symm⟩
  let e := AlgEquiv.ofInjectiveField f
  refine ⟨(e.symm.toAlgHom.comp (inclusion he)).toRingHom,fun b => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (inclusion he b))

theorem finite_over_roots [Finite I]
    (h : FiniteDimensional (cutBase L (algebraMap k M ∘ A))
      (cutPoint L (algebraMap k M ∘ A) z)) :
    FiniteDimensional E (adjoin E (Set.range z)) := by
  let D := cutBase L (algebraMap k M ∘ A)
  let N := cutPoint L (algebraMap k M ∘ A) z
  obtain ⟨r,hr⟩ := cutBase_to_roots (M:=M) L E A
  letI : Algebra D E := r.toAlgebra
  letI := IsScalarTower.of_algebraMap_eq (R:=D) (S:=E) (A:=M) fun b => (hr b).symm
  letI : Algebra.IsAlgebraic D N := Algebra.IsAlgebraic.of_finite D N
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨i,rfl⟩
  have ha := Algebra.IsAlgebraic.isAlgebraic (R:=D) (cutCoords L (algebraMap k M ∘ A) z i)
  have he : IsAlgebraic D (z i) := (ha.isIntegral.map N.val).isAlgebraic
  exact (he.tower_top E).isIntegral

end Septic.Motions
