import Septic.NinetyHodgeConjugacy
import Septic.NinetyHodgeSpectrum
import Septic.NinetyHodgePeriod

/-! Записка 52. §4. Все три списка весов реализованы одновременно на одной десятимерной половине. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

variable [CharZero k] [IsAlgClosed k] {g : A7} {x : k}

theorem order_two (hs : s^2 = -7) (hg : orderOf g = 2) (hx : IsPrimitiveRoot x 2) :
    SpectrumAt (half hs g) x weights2 := by
  have he : orderOf (fourCycle^2) = 2 := by
    rw [orderOf_pow' fourCycle (by decide : (2:ℕ) ≠ 0),fourCycle_order]; rfl
  have hsign : sign (fourCycle^2) = 1 := by rw [map_pow,fourCycle_even,one_pow]
  have hc : IsConj (fourCycle^2) g.val := by
    rw [isConj_iff_cycleType_eq,power_type (Or.inl rfl) he hsign,
      power_type (Or.inl rfl) ((Subgroup.orderOf_coe g).trans hg)
        (mem_alternatingGroup.mp g.property)]
  obtain ⟨σ,hσ⟩ := isConj_iff.mp hc
  refine spectrum_of_traces (by decide : 0 < 2) (power_identity hs hg) hx.pow_eq_one _ ?_
  intro a
  rw [power_trace hs hsign hσ,← pow_mul,trace_eq,
    trace_four_table (⟨2*a.val,by omega⟩ : Fin 4)]
  exact even_two _ hx a

theorem order_four (hs : s^2 = -7) (hg : orderOf g = 4) (hx : IsPrimitiveRoot x 4) :
    SpectrumAt (half hs g) x weights4 := by
  have hc : IsConj fourCycle g.val := by
    rw [isConj_iff_cycleType_eq,power_type (Or.inr rfl) fourCycle_order fourCycle_even,
      power_type (Or.inr rfl) ((Subgroup.orderOf_coe g).trans hg)
        (mem_alternatingGroup.mp g.property)]
  obtain ⟨σ,hσ⟩ := isConj_iff.mp hc
  refine spectrum_of_traces (by decide : 0 < 4) (power_identity hs hg) hx.pow_eq_one _ ?_
  intro a
  rw [power_trace hs fourCycle_even hσ,trace_eq,trace_four_table]
  exact even_four _ hx a

theorem order_seven (hg : orderOf g = 7) (hx : IsPrimitiveRoot x 7) :
    ∃ (s : k) (hs : s^2 = -7), SpectrumAt (half hs g) x weights7 := by
  have hc : turn.IsCycle := isCycle_finRotate_of_le (by decide : 2 ≤ 7)
  have he : IsConj turn g.val := by
    rw [isConj_iff_cycleType_eq,seven_type ((Subgroup.orderOf_coe g).trans hg),
      hc.cycleType,support_finRotate (n:=5)]
    rfl
  obtain ⟨σ,hσ⟩ := isConj_iff.mp he
  let s := nextRoot σ (period x)
  have hs : s^2 = -7 := next_sq (period_sq hx) _
  refine ⟨s,hs,spectrum_of_traces (by decide : 0 < 7) (power_identity hs hg) hx.pow_eq_one _ ?_⟩
  intro a
  have hu : sign turn = 1 := (sign_finRotate 6).trans (by decide)
  rw [power_trace hs hu hσ,show nextRoot σ s = _ from next_next σ (period x),trace_eq,
    trace_seven_table]
  exact period_powers hx a

theorem half_realizes : Realizes k Row 4 14 27 := by
  intro p q r x y z hp hq hr hx hy hz
  obtain ⟨s,hs,h⟩ := order_seven hr hz
  exact ⟨half hs,⟨_,order_two hs hp hx,costs.1⟩,⟨_,order_four hs hq hy,costs.2.1⟩,
    ⟨_,h,costs.2.2⟩⟩

end Hodge

end Septic.Ninety
