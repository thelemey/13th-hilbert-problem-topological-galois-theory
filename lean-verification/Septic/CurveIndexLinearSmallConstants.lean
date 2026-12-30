import Septic.CurveIndexSurfaceSwap
import Septic.MotionsMatrixBase

/-! Записка 04. §7, лемма 4. Все заранее выбранные константы принадлежат малому полю определения. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open IntermediateField Motions
open scoped Classical IntermediateField
variable {F C₀ E I J : Type} [Field F] [Field C₀] [Field E] [Algebra F C₀]
    [Algebra C₀ E] [Algebra F E] [IsScalarTower F C₀ E] {S : Set E} {v : I × J → C₀}

theorem common_constants [IsAlgClosed F] (ht : IsTranscendenceBasis F v)
    (hi : AlgebraicIndependent (adjoin F S) (algebraMap C₀ E ∘ v)) {a : C₀}
    (ha : algebraMap C₀ E a ∈ adjoin F S) : ∃ c : F, algebraMap F C₀ c = a := by
  have he : IsAlgebraic F a := by
    by_contra hn
    have hu : Transcendental F (algebraMap C₀ E a) :=
      (transcendental_algebraMap_iff (algebraMap C₀ E).injective).mpr hn
    have hx : AlgebraicIndependent F (fun _ : Unit => algebraMap C₀ E a) :=
      algebraicIndependent_unique_type_iff.mpr hu
    have hh := independent_exchange hx (fun _ => ha) hi
    exact (hh.transcendental ()) (cutBase_algebraic ht a)
  have hm := mem_algebraicClosure_iff.mpr he
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F C₀)] at hm
  exact mem_bot.mp hm

end Septic.CurveIndex
