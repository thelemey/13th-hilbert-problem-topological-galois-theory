import Septic.QuarticMotionBoundedBranches
import Septic.PlacesValueRelation

/-! Записка 62. §9. Несравнимость различных продолжений при произвольном ранге нормирования. -/
namespace Septic.QuarticMotion
open Polynomial IntermediateField
open scoped Classical
variable {L M N : Type} [Field L] [Field M] [Field N] [Algebra L M] [Algebra L N]
    {V : ValuationSubring M} {W : ValuationSubring N} {x : M}

theorem SameBase.equal_of_le [Algebra.IsAlgebraic L M] {T : ValuationSubring M}
    (h : SameBase L V T) (hle : T ≤ V) : V = T := by
  apply le_antisymm _ hle
  intro a ha
  by_cases hn : a = 0
  · rw [hn]; exact T.zero_mem
  obtain ⟨n,b,hp,he⟩ := Places.value_power T hn (Algebra.IsAlgebraic.isAlgebraic (R:=L) a)
  have hc : T.valuation (algebraMap L M b) ≤ T.valuation (a ^ n) := by
    rw [map_pow,he]
  obtain ⟨u,hu⟩ := (T.valuation_le_iff _ _).mp hc
  have hb : algebraMap L M b ∈ T := (h b).mp (hu ▸ mul_mem (hle u.property) (pow_mem ha n))
  apply T.mem_of_valuation_le_one
  by_contra! hgt
  exact (one_lt_pow₀ hgt hp.ne').not_ge (he.trans_le ((T.valuation_le_one_iff _).mpr hb))

end Septic.QuarticMotion
