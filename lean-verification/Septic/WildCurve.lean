import Septic.WildExtension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Записка 56. §3. Конечное расширение поля кривой в произвольной характеристике. -/
namespace Septic.Wild
open Finset Module Frobenius
open scoped Classical WithZero
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] {v : Valuation K ℤᵐ⁰} {w : Valuation L ℤᵐ⁰}
open IntermediateField
variable [IsScalarTower k K L]

theorem upstairs [FiniteDimensional K L] (h : CurveField k K) : CurveField k L := by
  refine ⟨?_,by rw [← trdeg_add_eq k K,h.trdeg,trdeg_eq_zero (R:=K),add_zero]⟩
  let j := IsScalarTower.toAlgHom k K L
  obtain ⟨s,hs,he⟩ := fg_def.mp h.fg
  obtain ⟨u,hu,hg⟩ := fg_def.mp (fg_of_noetherian (⊤ : IntermediateField K L))
  let B := u ∪ j '' s
  let A := adjoin k B
  have hh : j.fieldRange ≤ A := by
    rw [AlgHom.fieldRange_eq_map,← he,adjoin_map]
    exact adjoin_le_iff.mpr (fun b hb => subset_adjoin k B (Or.inr hb))
  refine fg_def.mpr ⟨B,hu.union (hs.image _),eq_top_iff.mpr fun a _ => ?_⟩
  have ha : a ∈ adjoin K u := by rw [hg];trivial
  refine adjoin_induction K (p := fun b _ => b ∈ A) ?_ ?_ ?_ ?_ ?_ ha
  · exact fun b hb => subset_adjoin k B (Or.inl hb)
  · exact fun b => hh (show j b ∈ j.fieldRange from ⟨b,rfl⟩)
  · exact fun _ _ _ _ => A.add_mem
  · exact fun _ _ => A.inv_mem
  · exact fun _ _ _ _ => A.mul_mem

end Septic.Wild
