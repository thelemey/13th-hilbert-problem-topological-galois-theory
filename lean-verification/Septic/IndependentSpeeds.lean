import Septic.RangeBasis
import Septic.TwoParameters

/-! Записка 47. Семь скоростей остаются независимыми
после алгебраического замыкания поля семи правых меток. -/
namespace Septic
open IntermediateField
variable {F N : Type} [Field F] [Field N] [Algebra F N] {T v : Label → N}

theorem trdeg_algebraic_top (k E M : Type) [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra k M] [Algebra E M] [IsScalarTower k E M]
    [Algebra.IsAlgebraic E M] : Algebra.trdeg k M = Algebra.trdeg k E := by
  rw [← trdeg_add_eq k E,trdeg_eq_zero (R := E),add_zero]

theorem independent_speeds (hi : AlgebraicIndependent F (Sum.elim T v)) :
    let E := adjoin F (Set.range T)
    let M := algebraicClosure E N
    AlgebraicIndependent M v ∧
      ∃ t : Label → M, IsTranscendenceBasis F t ∧ algebraMap M N ∘ t = T := by
  intro E M
  have ht : AlgebraicIndependent F T := hi.comp (Sum.inl : Label → Label ⊕ Label) Sum.inl_injective
  have he : AlgebraicIndependent F (Sum.elim v T) := by
    have hh : Sum.elim v T = Sum.elim T v ∘ Equiv.sumComm Label Label := by
      funext i; cases i <;> rfl
    rw [hh]
    exact hi.comp _ (Equiv.sumComm _ _).injective
  have hv : AlgebraicIndependent E v :=
    algebraicIndependent_adjoin_iff.mpr (AlgebraicIndependent.sumElim_iff.mp he).2
  let t (i : Label) : M := algebraMap E M ⟨T i,subset_adjoin F _ (Set.mem_range_self i)⟩
  have hT : algebraMap M N ∘ t = T := rfl
  letI : IsScalarTower F M N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hj : AlgebraicIndependent F t := AlgebraicIndependent.of_comp
    (IsScalarTower.toAlgHom F M N) (hT.symm ▸ ht)
  refine ⟨hv.algebraicClosure,t,hj.isTranscendenceBasis_of_trdeg_le_of_finite ?_,hT⟩
  rw [trdeg_algebraic_top F E M]
  exact trdeg_generators F T

end Septic
