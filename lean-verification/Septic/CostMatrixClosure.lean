import Septic.CostMatrixBase

/-! Записка 60. §4. Относительное алгебраическое замыкание поля коэффициентов внутри произвольного геометрического поля. -/
namespace Septic.Cost
open IntermediateField Torus
open scoped Classical IntermediateField
variable {k M I : Type} [Field k] [Field M] [Algebra k M] {x : I → M} {c : I → k} {a : I}
variable [Fintype I]

theorem algebraic_galois [CharZero k] [IsAlgClosed M] (D : IntermediateField k M)
    (ha : Algebra.IsAlgebraic D M) : IsGalois D M := by
  letI : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  letI : IsAlgClosure D M := ⟨inferInstance,ha⟩
  exact IsAlgClosure.isGalois D M

theorem matrix_closure [CharZero k] [IsAlgClosed M] (hi : AlgebraicIndependent k x) :
    ∃ (L : IntermediateField k M) (z : I → L), IsAlgClosed L ∧ AlgebraicIndependent k z ∧
      IsGalois (matrixBase k z) L ∧ ∀ i, (z i).val = x i := by
  let B := matrixBase k x
  let L := (algebraicClosure B M).restrictScalars k
  let z (i) : L := ⟨x i,mem_algebraicClosure_iff.mpr (matrixBase_algebraic k x i)⟩
  let D := matrixBase k z
  have he : D.map L.val = B := matrixBase_map L.val z
  have ha : Algebra.IsAlgebraic D L := by
    refine ⟨fun y => ?_⟩
    apply (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom D L M)
      (IsScalarTower.toAlgHom D L M).injective).mp
    have hh : IsAlgebraic B (y.val : M) := mem_algebraicClosure_iff.mp y.property
    refine transport_algebraic (RingHom.id M) (fun b : B => ?_) hh
    have hb : b.val ∈ D.map L.val := by rw [he];exact b.property
    obtain ⟨u,hu,he⟩ := hb
    change IsAlgebraic D (b.val : M)
    rw [← he]
    exact isAlgebraic_algebraMap (⟨u,hu⟩ : D)
  letI : IsAlgClosed L := (algebraicClosure.isAlgClosure B M).isAlgClosed
  exact ⟨L,z,inferInstance,AlgebraicIndependent.of_comp L.val hi,
    algebraic_galois D ha,fun _ => rfl⟩

end Septic.Cost
