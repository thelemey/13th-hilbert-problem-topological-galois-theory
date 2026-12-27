import Septic.DifferentialRank

/-! Записка 41, лемма 2. При ранге один вся прямая порождена
дифференциалом отношения разностей. Это отношение не меняется при
умножении всех семи значений на один ненулевой элемент. -/
namespace Septic
open Module Submodule
open scoped KaehlerDifferential

variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}

def ratioSeven (y : Label → M) := (y 0 - y 1) / (y 0 - y 2)

theorem ratioSeven_scale {t : M} (ht : t ≠ 0) :
    ratioSeven (fun i => t * y i) = ratioSeven y := by
  rw [ratioSeven,ratioSeven,← mul_sub,← mul_sub,mul_div_mul_left _ _ ht]

theorem ratio_mem (k : Type) [Field k] [Algebra k M] (y : Label → M) :
    KaehlerDifferential.D k M (ratioSeven y) ∈ diffSpan k y := by
  let S := diffSpan k y
  rw [ratioSeven,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,map_sub,map_sub]
  exact S.add_mem (S.smul_mem _ (S.smul_mem _ (S.sub_mem (diff_mem k y 0) (diff_mem k y 2))))
    (S.smul_mem _ (S.sub_mem (diff_mem k y 0) (diff_mem k y 1)))

variable [CharZero M] [IsAlgClosed k]

theorem ratio_ne_zero (h : Realizes k y) (hi : Function.Injective y) :
    KaehlerDifferential.D k M (ratioSeven y) ≠ 0 := by
  have ht : Transcendental k (ratioSeven y) := by
    intro he
    have hh := mem_algebraicClosure_iff.mpr he
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k M)] at hh
    exact difference_ratio_outside h hi hh
  have hl := (wedge_ne_iff_linear k ![ratioSeven y]).mp
    ((wedge_ne_iff_independent k _).mpr (algebraicIndependent_iff_transcendental.mpr ht))
  exact hl.ne_zero 0

theorem diffRank_pos (h : Realizes k y) (hi : Function.Injective y) :
    0 < diffRank k y := by
  let v : diffSpan k y := ⟨_,ratio_mem k y⟩
  letI : Nontrivial (diffSpan k y) := ⟨v,0,fun he =>
    ratio_ne_zero h hi (congrArg Subtype.val he)⟩
  exact finrank_pos

theorem ratio_line (h : Realizes k y) (hi : Function.Injective y) (hr : diffRank k y = 1) :
    (M ∙ KaehlerDifferential.D k M (ratioSeven y)) = diffSpan k y := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact (span_singleton_le_iff_mem _ _).mpr (ratio_mem k y)
  · rw [finrank_span_singleton (ratio_ne_zero h hi)]
    exact hr.symm

end Septic
