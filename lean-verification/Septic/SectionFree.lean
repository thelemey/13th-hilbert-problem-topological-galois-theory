import Septic.SectionInclusion
import Septic.TwoParameters

/-! Записка 44, §9. При независимых f,g функция g не алгебраична
над полем наклона и свободного члена. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F E M : Type} [Field F] [Field E] [Field M]
    [Algebra F E] [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    {t : M} {f g : E}

theorem section_free (hi : AlgebraicIndependent F ![f,g]) (ht : Transcendental E t) :
    Transcendental (sectionField F t f g) (algebraMap E M g) := by
  let D := sectionField F t f g
  let S := algebraicClosure D M
  have hd : Algebra.trdeg F D ≤ 2 := by
    have hu := trdeg_generators F ![t,intercept t f g]
    have he : Set.range ![t,intercept t f g] = {t,intercept t f g} := by
      ext z
      simp [or_comm,eq_comm]
    rw [he] at hu
    simpa using hu
  intro h
  have hg : algebraMap E M g ∈ S := mem_algebraicClosure_iff.mpr h
  have hm : t ∈ S := S.algebraMap_mem (⟨t,subset_adjoin F _ (by simp)⟩ : D)
  have hc : intercept t f g ∈ S := S.algebraMap_mem
    (⟨intercept t f g,subset_adjoin F _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ : D)
  have hf : algebraMap E M f ∈ S := by
    have hh := S.sub_mem hc (S.mul_mem hm hg)
    rwa [intercept,add_sub_cancel_right] at hh
  let u := Sum.elim ![t] (algebraMap E M ∘ ![f,g])
  have hu : AlgebraicIndependent F u :=
    hi.sumElim_comp (algebraicIndependent_iff_transcendental.mpr ht)
  have hx (i) : u i ∈ S := by
    rcases i with i|i
    · fin_cases i; exact hm
    · fin_cases i
      · exact hf
      · exact hg
  let y (i) : S := ⟨u i,hx i⟩
  have hy : AlgebraicIndependent F y := AlgebraicIndependent.of_comp (S.val.restrictScalars F) hu
  have hl := hy.cardinalMk_le_trdeg
  rw [← trdeg_add_eq F D,trdeg_eq_zero (R := D),add_zero] at hl
  have hh := hl.trans hd
  norm_num at hh

end Septic
