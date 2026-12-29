import Septic.FrobeniusDivisorDegree
import Septic.CurveResidue

/-! Записка 54. §4. Оценка кратности в слое. При двух разных местах сумма их кратностей не превышает степени. -/
namespace Septic.Frobenius
open Finset Polynomial IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [IsAlgClosed F] [Field M] [CharP M 17] [Algebra F M]
    {x : M} {v : Valuation M ℤᵐ⁰}

open Module
variable {u : Valuation M ℤᵐ⁰} (h : CurveField F M) (hx : Transcendental F x)

omit [IsAlgClosed F] [CharP M 17] in
theorem shifted_degree (F : Type) [Field F] [Algebra F M] (x : M) (a : F) :
    finrank F⟮x - algebraMap F M a⟯ M = finrank F⟮x⟯ M := by
  let A := F⟮x-algebraMap F M a⟯
  have he : x ∈ A := by simpa using A.add_mem (mem_adjoin_simple_self F _) (A.algebraMap_mem a)
  have he' : A = F⟮x⟯ := le_antisymm (adjoin_simple_le_iff.mpr
    (F⟮x⟯.sub_mem (mem_adjoin_simple_self _ _) (F⟮x⟯.algebraMap_mem a))) (adjoin_simple_le_iff.mpr he)
  exact congrArg (fun D : IntermediateField F M => finrank D M) he'

include h hx

theorem order_sum_bound {S : Finset (Valuation M ℤᵐ⁰)}
    (hs : ∀ v ∈ S, CurvePlace F v ∧ v x < 1) :
    ∑ v ∈ S, placeOrder v x ≤ (finrank F⟮x⟯ M : ℤ) := by
  obtain ⟨T,ht,he⟩ := divisor_degree h hx
  have hn : x ≠ 0 := by rintro rfl; exact hx isAlgebraic_zero
  have hl : S ⊆ T := fun v hv => (ht v).mpr (hs v hv)
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg hl (fun v hv _ =>
    ((order_pos _ hn).mpr ((ht v).mp hv).2).le)

theorem index_le (hv : CurvePlace F v) (hz : v x < 1) :
    placeOrder v x ≤ (finrank F⟮x⟯ M : ℤ) := by
  simpa only [sum_singleton] using order_sum_bound h hx (S:={v}) (by
    intro w hw
    rw [mem_singleton.mp hw]
    exact ⟨hv,hz⟩)

theorem two_indices (hv : CurvePlace F v) (hz : v x < 1)
    (hu : CurvePlace F u) (hz' : u x < 1) (hne : v ≠ u) :
    placeOrder v x + placeOrder u x ≤ (finrank F⟮x⟯ M : ℤ) := by
  have hh := order_sum_bound h hx (S:={v,u}) (by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact ⟨hv,hz⟩
    · exact ⟨hu,hz'⟩)
  rwa [sum_insert (by simpa using hne),sum_singleton] at hh

end Septic.Frobenius
