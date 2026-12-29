import Septic.RegularEstimates
import Septic.TraceList
import Septic.CriticalArithmetic

/-! Записка 51. Теорема 2 для регулярного поля кривой и всех следовых свидетелей в композите. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField TensorProduct
variable {K F M T : Type} [Field K] [Field F] [Field M] [Field T]
    [Algebra K F] [Algebra K M] [Algebra K T] [Algebra M T] [Algebra F T]
    [IsScalarTower K M T] [IsScalarTower K F T] [Algebra.IsAlgebraic K F]
    {X : Label → M}
open Descent Quarter
variable {k : Type} [Field k] [Algebra k F]

structure FiniteTraceTest (k K F : Type) [Field k] [Field K] [Field F] [Algebra k F]
    [Algebra K F] [Algebra F T] (Y : Label → T) (i : Label) : Prop where
  estimates : Estimates F Y i
  descends : Descends K F Y
  finite : (traceData k Y F).Finite
  bound : (traceData k Y F).ncard ≤ 8*estimates.N
  contains : ∀ (B : Frame F) (D : F), TraceCandidate k Y B D →
    criticalData B ∈ criticalList estimates.V estimates.U ∧
    (projectiveData (entries B),D) ∈ fullList estimates.V estimates.U
  degree : ∀ (B : Frame F) (D : F), TraceCandidate k Y B D →
    FiniteDimensional K (criticalField K B) ∧ finrank K (criticalField K B) ≤ estimates.N

variable [CharZero K] [CharZero F] [CharZero T] [IsAlgClosed F]

theorem regular_trace_test (k : Type) [Field k] [Algebra k F]
    (hg : adjoin M (Set.range (algebraMap F T)) = ⊤)
    (hr : algebraicClosure K M = ⊥) (h : CurveField K M) (r : Moves K X)
    (hi : Function.Injective X) (hx : Hamilton X) (hp : ∏ i, X i = -1) (i : Label) :
    FiniteTraceTest k K F (algebraMap M T ∘ X) i := by
  obtain ⟨H,hd,hf,hb,he⟩ := regular_test hg hr k h r hi hx hp i
  have ht := trace_subset (F:=F) k (algebraMap M T ∘ X)
  refine ⟨H,hd,hf.subset ht,(Set.ncard_le_ncard ht hf).trans hb,?_,
    fun B D hc => he B D hc.ratios⟩
  intro B D hc
  have h₀ : ∏ i, (algebraMap M T ∘ X) i = -1 := by
    simp only [Function.comp_apply,← map_prod,hp,map_neg,map_one]
  obtain ⟨hm,hu,_⟩ := H.on_list (hx.map _) h₀ hc.ratios
  exact ⟨hm,hu⟩

end Septic.Parameters
