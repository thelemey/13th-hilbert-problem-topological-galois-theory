import Septic.DataOrbit
import Septic.GaloisFour
import Septic.ProductInside

/-! Записка 51. При расширении регулярного основного поля степень набора алгебраических координат сохраняется. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Option F)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Y : Label → F}
open Quarter
variable {B : Frame F} {s t u w' p q : F}
open Descent
variable {G : Frame F} {r : F}
variable {K : Type} [Field K] [Algebra K F]
variable {E Ω : Type} [Field E] [Field Ω] [Algebra K E] [Algebra K Ω] [Algebra E Ω]
    [IsScalarTower K E Ω] [CharZero K] [Algebra.IsAlgebraic K F]

omit [CharZero K] [Algebra.IsAlgebraic K F] in
theorem adjoin_image_data {ι : Type} (Z : ι → F) (j : F →ₐ[K] Ω) :
    adjoin E (Set.range (j.comp (adjoin K (Set.range Z)).val)) =
    adjoin E (Set.range (j ∘ Z)) := by
  let D := adjoin K (Set.range Z)
  let A := adjoin E (Set.range (j ∘ Z))
  have hl : D ≤ (A.restrictScalars K).comap j := by
    apply adjoin_le_iff.mpr
    rintro a ⟨i,rfl⟩
    exact subset_adjoin E (Set.range (j ∘ Z)) ⟨i,rfl⟩
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro a ⟨b,rfl⟩
    exact hl b.property
  apply adjoin_le_iff.mpr
  rintro a ⟨i,rfl⟩
  exact subset_adjoin E _ ⟨⟨Z i,subset_adjoin K _ (Set.mem_range_self i)⟩,rfl⟩

theorem regular_data {ι : Type} (hc : algebraicClosure K E = ⊥) (Z : ι → F) (j : F →ₐ[K] Ω) :
    finrank E (adjoin E (Set.range (j ∘ Z))) = finrank K (adjoin K (Set.range Z)) := by
  obtain ⟨T,e,he,_⟩ := tensor_inside hc (j.comp (adjoin K (Set.range Z)).val)
  rw [← adjoin_image_data,← he]
  exact tensor_degree e

theorem regular_critical (hc : algebraicClosure K E = ⊥) (B : Frame F) (j : F →ₐ[K] Ω) :
    finrank E (criticalField E (movedFrame j.toRingHom B)) = finrank K (criticalField K B) := by
  unfold criticalField
  rw [moved_data]
  exact regular_data hc _ j

end Septic.Parameters
