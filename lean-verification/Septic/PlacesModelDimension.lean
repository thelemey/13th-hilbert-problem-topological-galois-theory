import Septic.PlacesIntercept
import Septic.TwoParameters

/-! Записка 59. §5. Четыре независимых элемента малого поля с добавленной константой. -/
namespace Septic.Places
open IntermediateField Cardinal
open scoped Classical IntermediateField
variable {F B Ω : Type} [Field F] [Field B] [Field Ω] [Algebra F B] [Algebra B Ω]
    [Algebra F Ω] [IsScalarTower F B Ω] {a : Ω} {y : Fin 3 → B}

omit [Algebra F Ω] [Algebra B Ω] [IsScalarTower F B Ω] in
theorem first_pair (hi : AlgebraicIndependent F y) :
    AlgebraicIndependent F ![y 0,y 1] := by
  rw [show ![y 0,y 1] = y ∘ Fin.castSucc by funext i; fin_cases i <;> rfl]
  exact hi.comp Fin.castSucc (Fin.castSucc_injective 2)

theorem dimension_four (hi : AlgebraicIndependent F y) (ha : Transcendental B a) :
    4 ≤ Algebra.trdeg F B⟮a⟯ := by
  let M := B⟮a⟯
  let z : M := ⟨a,mem_adjoin_simple_self B a⟩
  have ht : Transcendental B z := fun h => ha (h.algHom M.val)
  have he : AlgebraicIndependent F (Sum.elim ![z] (algebraMap B M ∘ y)) :=
    hi.sumElim_comp (algebraicIndependent_iff_transcendental.mpr ht)
  have hl := he.cardinalMk_le_trdeg
  rw [mk_sum,mk_fin,mk_fin] at hl
  norm_num at hl
  exact hl

theorem three_elements (F B : Type) [Field F] [Field B] [Algebra F B] (h : Algebra.trdeg F B = 3) :
    ∃ y : Fin 3 → B, AlgebraicIndependent F y := by
  obtain ⟨s,hb⟩ := exists_isTranscendenceBasis F B
  have hl : #(Fin 3) ≤ #s := by rw [hb.cardinalMk_eq_trdeg,mk_fin,h];norm_num
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hl
  exact ⟨Subtype.val ∘ f,hb.1.comp f f.injective⟩

end Septic.Places
