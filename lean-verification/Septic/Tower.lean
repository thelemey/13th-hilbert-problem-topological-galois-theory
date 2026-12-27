import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Записки 02 и 39. Общая база k, фиксированное объемлющее поле Ω.
Поля E, F, D рассматриваются как подполя Ω. -/
namespace Septic

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
variable {K L E F : IntermediateField k Ω}

/-- At each step the field of parameters may be chosen anew. -/
def Step (E F : IntermediateField k Ω) : Prop :=
  ∃ D : IntermediateField k Ω, D ≤ E ∧ Algebra.trdeg k D < 3 ∧
    ∃ x : Ω, IsAlgebraic D x ∧ F = E ⊔ IntermediateField.adjoin k {x}

theorem Step.le (h : Step E F) : E ≤ F := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h
  exact le_sup_left

inductive Tower (K : IntermediateField k Ω) : IntermediateField k Ω → Prop
  | refl : Tower K K
  | snoc {E F : IntermediateField k Ω} : Tower K E → Step E F → Tower K F

theorem Tower.le (h : Tower K E) : K ≤ E := by
  induction h with
  | refl => exact le_rfl
  | snoc _ step ih => exact ih.trans step.le

theorem Tower.trans (h : Tower K E) (h' : Tower E F) : Tower K F := by
  induction h' with
  | refl => exact h
  | snoc _ step ih => exact ih.snoc step

/-- Cut a successful tower immediately before the first change in the
intersection. No Galois or normality assumption is needed for this cut. -/
theorem Tower.first_drop (h : Tower K F) (hKL : K ≤ L) (hF : F ⊓ L ≠ K) :
    ∃ E E' : IntermediateField k Ω, Tower K E ∧ E ⊓ L = K ∧ Step E E' ∧
      E' ⊓ L ≠ K ∧ Tower E' F := by
  induction h with
  | refl => exact (hF (inf_eq_left.mpr hKL)).elim
  | @snoc E F hist step ih =>
    by_cases hE : E ⊓ L = K
    · exact ⟨E, F, hist, hE, step, hF, .refl⟩
    · obtain ⟨B, C, t, b, s, c, u⟩ := ih hE
      exact ⟨B, C, t, b, s, c, u.snoc step⟩

theorem Tower.first_drop_of_mem (h : Tower K F) (hKL : K ≤ L)
    {x : Ω} (hx : x ∈ L) (hxK : x ∉ K) (hxF : x ∈ F) :
    ∃ E E' : IntermediateField k Ω, Tower K E ∧ E ⊓ L = K ∧ Step E E' ∧
      E' ⊓ L ≠ K ∧ Tower E' F := by
  apply h.first_drop hKL
  intro heq
  have hm : x ∈ F ⊓ L := ⟨hxF, hx⟩
  exact hxK (heq ▸ hm)

end Septic
