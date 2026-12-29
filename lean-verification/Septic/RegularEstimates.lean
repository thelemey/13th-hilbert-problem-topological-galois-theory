import Septic.RegularCurve
import Septic.ScalarExtensionAction
import Septic.CriticalDegree
import Septic.ConjugateConfiguration

/-! Записка 51. Списки и оценки на регулярном общем слое после алгебраического замыкания поля параметров. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField TensorProduct
variable {K F M T : Type} [Field K] [Field F] [Field M] [Field T]
    [Algebra K F] [Algebra K M] [Algebra K T] [Algebra M T] [Algebra F T]
    [IsScalarTower K M T] [IsScalarTower K F T] [Algebra.IsAlgebraic K F]
    {X : Label → M} (hg : adjoin M (Set.range (algebraMap F T)) = ⊤)
include hg
variable [CharZero K] (hr : algebraicClosure K M = ⊥)
include hr

omit hg hr [CharZero K] [Algebra.IsAlgebraic K F] in
theorem moving_injective [IsAlgClosed F] {Y : Label → T} (r : Moves F Y)
    (hi : Function.Injective Y) : ∃ j, Transcendental F (Y j) := by
  obtain ⟨σ,he⟩ := (r.transport 0 1).1
  refine ⟨0,fun h => ?_⟩
  have hm := mem_algebraicClosure_iff.mpr h
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F T)] at hm
  obtain ⟨a,ha⟩ := mem_bot.mp hm
  have hh : Y 0 = Y 1 := ha.symm.trans ((σ.commutes a).symm.trans
    ((congrArg σ ha).trans he))
  exact (by decide : (0:Label) ≠ 1) (hi hh)

variable [CharZero T] [IsAlgClosed F]

theorem regular_estimates (h : CurveField K M) (r : Moves K X) (hi : Function.Injective X)
    (i : Label) : Estimates F (algebraMap M T ∘ X) i ∧ Descends K F (algebraMap M T ∘ X) := by
  have ht := curve_over_constants hg h
  have hu := scalar_extension_moves hg hr r
  exact ⟨estimates ht hu (moving_injective hu ((algebraMap M T).injective.comp hi)) i,
    scalar_extension_descends hg hr X⟩

variable [CharZero F] {k : Type} [Field k] [Algebra k F]

theorem regular_test (k : Type) [Field k] [Algebra k F] (h : CurveField K M) (r : Moves K X)
    (hi : Function.Injective X) (hx : Hamilton X) (hp : ∏ i, X i = -1) (i : Label) :
    let Y := algebraMap M T ∘ X
    ∃ H : Estimates F Y i, Descends K F Y ∧
      (Estimates.feasible k Y F).Finite ∧ (Estimates.feasible k Y F).ncard ≤ 8*H.N ∧
      ∀ (B : Quarter.Frame F) (D : F), Estimates.AdmissibleRatio k Y B D →
        FiniteDimensional K (criticalField K B) ∧ finrank K (criticalField K B) ≤ H.N := by
  intro Y
  obtain ⟨H,hd⟩ := regular_estimates hg hr h r hi i
  have hh : Hamilton Y := hx.map _
  have he : ∏ i, Y i = -1 := by simp only [Y,Function.comp_apply,← map_prod,hp,map_neg,map_one]
  obtain ⟨hf,hu⟩ := H.finite_test k hh he
  refine ⟨H,hd,hf,hu,?_⟩
  rintro B D ⟨ha,T',Z,ho,hz,hq⟩
  obtain ⟨s,_,ht,_,hl⟩ := test_equation ha H.moving hh he ho hz hq i
  exact H.degree_bound hd (regular_of_trans ht) hl

end Septic.Parameters
