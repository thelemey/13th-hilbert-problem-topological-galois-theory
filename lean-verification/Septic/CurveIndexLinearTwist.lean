import Septic.CurveIndexSurfaceForms

/-! Записка 04. §7, лемма 4. Действие продолжения на инвариантных координатах. -/
namespace Septic.CurveIndex
open Finset Matrix IntermediateField
open scoped Classical Matrix IntermediateField
variable {C₀ E M I : Type} [Field C₀] [Field E] [Field M] [Algebra C₀ E]
    [Algebra C₀ M] [Algebra E M] [IsScalarTower C₀ E M] [Fintype I] [DecidableEq I]
    {V : Matrix I I E} {B : Matrix I I C₀} {σ : E ≃ₐ[C₀] E} {τ : M ≃ₐ[C₀] M}

omit [DecidableEq I] in
theorem transport_vector (hτ : ∀ a, τ (algebraMap E M a) = algebraMap E M (σ a))
    (hV : ∀ i j, σ (V i j) = ∑ l, V i l * algebraMap C₀ E (B l j)) (x : I → M) :
    τ ∘ (changeMatrix M V *ᵥ x) = changeMatrix M V *ᵥ (changeMatrix M B *ᵥ (τ ∘ x)) := by
  rw [Matrix.mulVec_mulVec]
  funext i
  simp only [Function.comp_apply,Matrix.mulVec,dotProduct,Matrix.mul_apply,changeMatrix,
    Matrix.map_apply,map_sum,map_mul,hτ,hV,← IsScalarTower.algebraMap_apply C₀ E M]

omit [DecidableEq I] [Algebra C₀ E] [Algebra C₀ M] [IsScalarTower C₀ E M] in
theorem fixed_vector (e : M ≃ₐ[E] M) (V : Matrix I I E) (x : I → M) :
    e ∘ (changeMatrix M V *ᵥ x) = changeMatrix M V *ᵥ (e ∘ x) := by
  funext i
  simp only [Function.comp_apply,Matrix.mulVec,dotProduct,changeMatrix,Matrix.map_apply,
    map_sum,map_mul,e.commutes]

omit [Algebra C₀ E] [Algebra C₀ M] [IsScalarTower C₀ E M] in
theorem vector_generated (hv : IsUnit V.det) (x : I → M) :
    adjoin E (Set.range (changeMatrix M V *ᵥ x)) = adjoin E (Set.range x) := by
  refine le_antisymm (adjoin_le_iff.mpr ?_) (chart_generated V hv x)
  rintro _ ⟨i,rfl⟩
  let D := adjoin E (Set.range x)
  exact matrix_vector_mem (B:=changeMatrix M V) (x:=x) (D:=D)
    (fun l j => D.algebraMap_mem (V l j)) (fun l => subset_adjoin _ _ (Set.mem_range_self l)) i

end Septic.CurveIndex
