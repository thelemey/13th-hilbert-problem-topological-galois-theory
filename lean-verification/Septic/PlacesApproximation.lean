import Septic.PlacesResidueFull
import Septic.PlacesValueFull

/-! Записка 59. §3. Явное приближение элемента с единичным вычетом частного. -/
namespace Septic.Places
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω]
open HasseWitt IsLocalRing
variable {V : ValuationSubring Ω} {W : ValuationSubring K} {j : Resid W →+* Resid V}

theorem approximate [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] (V : ValuationSubring Ω)
    (ht : Low k (restrictPlace K V)) {z : Ω} (hz : z ≠ 0) :
    ∃ y ∈ generation k K Ω, Reduces V (z / y) 1 := by
  obtain ⟨b,hb,he⟩ := value_full k K V z
  obtain ⟨a,ha⟩ := (V.valuation_eq_iff _ _).mp he.symm
  have hn : b ≠ 0 := by
    intro hh
    exact hz (ha.symm.trans (by rw [hh,mul_zero]))
  have hu : residue V a.val ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr a.isUnit
  obtain ⟨c,hc,hr⟩ := residue_full V ht (residue V a.val)
  refine ⟨b*c,mul_mem hb hc,?_⟩
  have h : Reduces V (a.val.val / c) 1 := by
    simpa only [div_self hu] using (show Reduces V a.val.val (residue V a.val) from
      ⟨a.val,rfl,rfl⟩).div hr hu
  rw [← ha,← div_div, mul_div_cancel_right₀ _ hn]
  exact h

end Septic.Places
