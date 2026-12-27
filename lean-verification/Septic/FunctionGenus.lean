import Septic.GapInvariance

/-! Записки 45–46. Род поля функций по числу лакун Вейерштрасса.
Для кривой множество значений по всем местам одноэлементно. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}

noncomputable def gapGenus (F M : Type) [Field F] [Field M] [Algebra F M] : ℕ :=
  sSup {n : ℕ | ∃ v : Valuation M ℤᵐ⁰, CurvePlace F v ∧ {i | IsGap F v i}.ncard = n}

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M)
include h

theorem CurveField.genus_eq (hv : CurvePlace F v) :
    gapGenus F M = {i | IsGap F v i}.ncard := by
  have he : {n : ℕ | ∃ w : Valuation M ℤᵐ⁰, CurvePlace F w ∧ {i | IsGap F w i}.ncard = n} =
      {{i | IsGap F v i}.ncard} := by
    ext i
    exact ⟨fun ⟨w,hw,hi⟩ => hi.symm.trans (h.gap_invariance hv hw),
      fun hi => ⟨v,hv,(Set.mem_singleton_iff.mp hi).symm⟩⟩
  rw [gapGenus,he,csSup_singleton]

theorem CurveField.canonical_le {d : Derivation F M M} (hd : d ≠ 0) :
    canonicalDegree d ≤ 2*(gapGenus F M:ℤ)-2 := by
  obtain ⟨w,hw⟩ := h.has_place
  rw [h.genus_eq hw]
  exact h.canonical_le_of_gaps hw hd (h.gap_bound hw)

theorem CurveField.genus_estimates {H : Prop} (hc : CanonicalBounds F M H) :
    12 ≤ gapGenus F M ∧ (H → 15 ≤ gapGenus F M) := by
  obtain ⟨d,hd⟩ := hc.1
  exact (hc.2 d hd).2.2 _ (h.canonical_le hd)

end Septic
