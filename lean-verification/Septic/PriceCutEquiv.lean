import Septic.PriceCutPeak
import Septic.PriceGenusEquiv
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Записка 58. §8. Перенос степени функции и координат при замене реализации кривой. -/
namespace Septic.Price
open Finset Module IntermediateField
open scoped Classical WithZero IntermediateField
variable {k U D : Type} [Field k] [Field U] [Field D] [Algebra k U] [Algebra k D]
    {n : ℕ} {f : Fin n → U} {v : Valuation U ℤᵐ⁰} {z : U}

theorem adjoin_equiv (e : U ≃ₐ[k] D) {s : Set U} (h : adjoin k s = ⊤) :
    adjoin k (e '' s) = ⊤ := by
  change adjoin k (e.toAlgHom '' s) = ⊤
  rw [← adjoin_map,h]
  apply top_le_iff.mp
  intro x _
  exact ⟨e.symm x,trivial,e.apply_symm_apply x⟩

theorem curve_equiv (e : U ≃ₐ[k] D) (hc : CurveField k U) : CurveField k D := by
  obtain ⟨s,hs,he⟩ := fg_def.mp hc.fg
  exact ⟨fg_def.mpr ⟨_,hs.image e,adjoin_equiv e he⟩,e.trdeg_eq.symm.trans hc.trdeg⟩

theorem pencil_equiv (e : U ≃ₐ[k] D) (z : U) :
    finrank k⟮z⟯ U = finrank k⟮e z⟯ D := by
  have he : k⟮z⟯.map e.toAlgHom = k⟮e z⟯ := by rw [adjoin_map,Set.image_singleton];rfl
  let i := (equivMap k⟮z⟯ e.toAlgHom).trans (equivOfEq he)
  exact Algebra.finrank_eq_of_equiv_equiv i.toRingEquiv e.toRingEquiv rfl

theorem cutSpan_map (e : U ≃ₐ[k] D) (f : Fin n → U) :
    (cutSpan k f).map e.toLinearEquiv.toLinearMap = cutSpan k (e ∘ f) := by
  rw [cutSpan,Submodule.map_span,Set.image_insert_eq]
  change Submodule.span k (insert (e 1) (e '' Set.range f)) = _
  rw [map_one,← Set.range_comp]
  rfl

theorem cutSpan_equiv (e : U ≃ₐ[k] D) (f : Fin n → U) :
    finrank k (cutSpan k (e ∘ f)) = finrank k (cutSpan k f) := by
  rw [← cutSpan_map]
  exact e.toLinearEquiv.finrank_map_eq _

theorem cutSpan_mem_equiv (e : U ≃ₐ[k] D) (f : Fin n → U) (x : U) :
    e x ∈ cutSpan k (e ∘ f) ↔ x ∈ cutSpan k f := by
  rw [← cutSpan_map]
  exact ⟨fun ⟨_,ha,he⟩ => e.injective he ▸ ha,fun hx => ⟨_,hx,rfl⟩⟩

end Septic.Price
