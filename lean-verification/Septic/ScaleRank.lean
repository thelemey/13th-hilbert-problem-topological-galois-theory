import Septic.RatioLine
import Septic.RankShift

/-! Записка 41, лемма 2. При ранге один умножение на t добавляет
к линейной оболочке ровно прямую, порождённую dt. -/
namespace Septic
open Module Submodule
open scoped KaehlerDifferential

variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}
variable [CharZero M] [IsAlgClosed k]

theorem diffSpan_scale (h : Realizes k y) (hi : Function.Injective y)
    (hr : diffRank k y = 1) {t : M} (ht : t ≠ 0) :
    diffSpan k (fun i => t * y i) = diffSpan k y ⊔ M ∙ KaehlerDifferential.D k M t := by
  let D := KaehlerDifferential.D k M
  let z (i : Label) := t * y i
  let S := diffSpan k z
  have he : diffSpan k y ≤ S := by
    rw [← ratio_line h hi hr,← ratioSeven_scale ht]
    exact (span_singleton_le_iff_mem _ _).mpr (ratio_mem k z)
  have hh : D t ∈ S := by
    obtain ⟨i,hi'⟩ : ∃ i, y i ≠ 0 := by
      by_contra! hz
      exact hi.ne (by decide : (0 : Label) ≠ 1) ((hz _).trans (hz _).symm)
    apply (S.smul_mem_iff hi').mp
    have hl := diff_mem k z i
    unfold z at hl
    rw [Derivation.leibniz] at hl
    exact (S.add_mem_iff_right (S.smul_mem t (he (diff_mem k y i)))).mp hl
  refine le_antisymm ?_ (sup_le he ((span_singleton_le_iff_mem _ _).mpr hh))
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [Function.comp_apply,Derivation.leibniz]
  exact add_mem (mem_sup_left ((diffSpan k y).smul_mem _ (diff_mem k y i)))
    (mem_sup_right ((M ∙ D t).smul_mem _ (mem_span_singleton_self _)))

theorem increase_scale {x : Fin 3 → M} (hx : IsTranscendenceBasis k x)
    (h : Realizes k y) (hi : Function.Injective y) (hr : diffRank k y = 1) :
    ∃ i, x i ≠ 0 ∧ diffRank k (fun j => x i * y j) = 2 := by
  obtain ⟨i,hh⟩ := missing_coordinate hx (show diffRank k y < 3 by omega)
  have ht := hx.1.ne_zero i
  refine ⟨i,ht,?_⟩
  rw [diffRank,diffSpan_scale h hi hr ht,rank_add_line hh]
  exact congrArg (· + 1) hr

end Septic
