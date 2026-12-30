import Septic.MotionsMatrixRankDrop
import Septic.AlgebraicTransport

/-! Записка 61. §6. Вложение поля матрицы в поле констант и алгебраичность оставшихся констант. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField
variable {F k E M I J : Type} [Field F] [Field k] [Field E] [Field M]
    [Algebra F k] [Algebra F M] [Algebra k M] [IsScalarTower F k M]
    {A : I × J → k} {z : I → M}

theorem cutBase_inside (F : Type) [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]
    (A : I × J → k) :
    let D := cutBase F (algebraMap k M ∘ A)
    ∃ r : D →+* k, ∀ b : D, algebraMap k M (r b) = b.val := by
  intro D
  let f := IsScalarTower.toAlgHom F k M
  have he : D ≤ f.fieldRange := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨A i,rfl⟩
  let e := AlgEquiv.ofInjectiveField f
  refine ⟨(e.symm.toAlgHom.comp (inclusion he)).toRingHom,fun b => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (inclusion he b))

theorem cutBase_rank {U : Type} [Fintype U] (y : U → M) :
    rank k y ≤ rank (cutBase F (algebraMap k M ∘ A)) y := by
  let D := cutBase F (algebraMap k M ∘ A)
  obtain ⟨r,hr⟩ := cutBase_inside (M:=M) F A
  letI : Algebra D k := r.toAlgebra
  letI := IsScalarTower.of_algebraMap_eq (R:=D) (S:=k) (A:=M) fun b => (hr b).symm
  exact rank_restrict y

theorem cutBase_algebraic (h : IsTranscendenceBasis F A) (b : k) :
    IsAlgebraic (cutBase F (algebraMap k M ∘ A)) (algebraMap k M b) := by
  let D := cutBase F (algebraMap k M ∘ A)
  letI := h.isAlgebraic_field
  refine transport_adjoin (algebraMap k M) ?_ ?_
    (Algebra.IsAlgebraic.isAlgebraic (R:=adjoin F (Set.range A)) b)
  · intro c
    rw [← IsScalarTower.algebraMap_apply F k M]
    exact algebraic_mem_of (D.algebraMap_mem _)
  rintro _ ⟨i,rfl⟩
  exact algebraic_mem_of (subset_adjoin F _ (Set.mem_range_self i))

end Septic.Motions
