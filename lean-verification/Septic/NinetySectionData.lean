import Septic.NinetyGeneralPair
import Septic.NinetySectionRegular

/-! Записка 52. База, над которой поле после специализации регулярно, и две функции общего сечения. -/
namespace Septic.Ninety
open IntermediateField
open scoped Classical IntermediateField
variable {F B A P k : Type} [Field F] [Field B] [Field A] [Field P] [Field k]
    [Algebra F B] [Algebra F A] [Algebra B A] [IsScalarTower F B A]
    [Algebra B P] [Algebra F P] [IsScalarTower F B P]
    [Algebra F k] [Algebra k P] [IsScalarTower F k P] {u : Fin 2 → k}

theorem independent_slope {r : A} {q : B} (hr : Transcendental B r)
    (hq : Transcendental F q) : AlgebraicIndependent F ![r,algebraMap B A q] := by
  apply independent_pair_iff.mpr
  refine ⟨(transcendental_algebraMap_iff (algebraMap B A).injective).mpr hq,?_⟩
  apply transcendental_over_adjoin hr
  · intro a
    rw [IsScalarTower.algebraMap_apply F B A]
    exact isAlgebraic_algebraMap _
  · rintro a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact isAlgebraic_algebraMap _

theorem section_constants (hu : IsTranscendenceBasis F u) (a : k) :
    IsAlgebraic F⟮algebraMap k P (u 1),algebraMap k P (u 0)⟯ (algebraMap k P a) := by
  let D := F⟮algebraMap k P (u 1),algebraMap k P (u 0)⟯
  letI := hu.isAlgebraic_field
  refine transport_adjoin (algebraMap k P) ?_ ?_
    (Algebra.IsAlgebraic.isAlgebraic (R:=adjoin F (Set.range u)) a)
  · intro c
    rw [← IsScalarTower.algebraMap_apply F k P]
    exact algebraic_mem_of (D.algebraMap_mem c)
  · rintro _ ⟨i,rfl⟩
    apply algebraic_mem_of
    fin_cases i
    · exact subset_adjoin F _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · exact subset_adjoin F _ (Set.mem_insert _ _)

omit [Algebra F A] [Algebra F B] [IsScalarTower F B A] [Algebra F P] [IsScalarTower F B P]
    [Algebra F k] [IsScalarTower F k P] in
theorem generate_larger [Algebra A P] [IsScalarTower B A P]
    (h : adjoin B (Set.range (algebraMap k P)) = ⊤) :
    adjoin A (Set.range (algebraMap k P)) = ⊤ := by
  have hh : adjoin B (Set.range (algebraMap k P)) ≤
      (adjoin A (Set.range (algebraMap k P))).restrictScalars B :=
    adjoin_le_iff.mpr (subset_adjoin A _)
  apply restrictScalars_injective B
  rw [restrictScalars_top]
  exact top_le_iff.mp (h ▸ hh)

end Septic.Ninety
