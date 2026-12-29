import Septic.CandidateTest
import Septic.FiniteGeneration

/-! Записка 51. Расширение констант алгебраическим полем сохраняет конечную порождённость и размерность один. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField TensorProduct
variable {K F M T : Type} [Field K] [Field F] [Field M] [Field T]
    [Algebra K F] [Algebra K M] [Algebra K T] [Algebra M T] [Algebra F T]
    [IsScalarTower K M T] [IsScalarTower K F T] [Algebra.IsAlgebraic K F]
    {X : Label → M} (hg : adjoin M (Set.range (algebraMap F T)) = ⊤)
include hg

include K in
theorem algebraic_over_curve : Algebra.IsAlgebraic M T := by
  have hh : adjoin M (Set.range (algebraMap F T)) ≤ algebraicClosure M T := by
    refine adjoin_le_iff.mpr ?_
    rintro z ⟨a,rfl⟩
    have hu := (Algebra.IsAlgebraic.isAlgebraic (R:=K) a).algHom
      (IsScalarTower.toAlgHom K F T)
    exact mem_algebraicClosure_iff.mpr (hu.tower_top M)
  rw [hg] at hh
  exact ⟨fun z => mem_algebraicClosure_iff.mp (hh (show z ∈ (⊤ : IntermediateField M T) from mem_top))⟩

omit [Algebra.IsAlgebraic K F] in
theorem fg_over_constants (h : CurveField K M) : (⊤ : IntermediateField F T).FG := by
  obtain ⟨S,hS,he⟩ := fg_def.mp h.fg
  let j := IsScalarTower.toAlgHom K M T
  let D := adjoin F (j '' S)
  have hl : adjoin K S ≤ (D.restrictScalars K).comap j :=
    adjoin_le_iff.mpr fun x hx => subset_adjoin F _ ⟨x,hx,rfl⟩
  rw [he] at hl
  refine fg_def.mpr ⟨j '' S,hS.image j,eq_top_iff.mpr fun z _ => ?_⟩
  have hz : z ∈ adjoin M (Set.range (algebraMap F T)) := by rw [hg]; trivial
  refine adjoin_induction M (p:=fun x _ => x ∈ D) ?_ (fun _ => hl mem_top)
    (fun _ _ _ _ ha hb => D.add_mem ha hb) (fun _ _ ha => D.inv_mem ha)
    (fun _ _ _ _ ha hb => D.mul_mem ha hb) hz
  rintro _ ⟨a,rfl⟩
  exact D.algebraMap_mem a

theorem curve_over_constants (h : CurveField K M) : CurveField F T := by
  haveI := algebraic_over_curve (K:=K) hg
  have he := trdeg_add_eq K M (A:=T)
  have hh := trdeg_add_eq K F (A:=T)
  rw [trdeg_eq_zero (R:=M),add_zero,h.trdeg] at he
  rw [trdeg_eq_zero (R:=K) (A:=F),zero_add,← he] at hh
  exact ⟨fg_over_constants hg h,hh⟩

end Septic.Parameters
