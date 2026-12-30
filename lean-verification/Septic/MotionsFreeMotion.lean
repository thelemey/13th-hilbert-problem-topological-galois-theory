import Septic.MotionsTupleMotion
import Septic.MotionsCutGeneration
import Septic.MotionsIncidenceEmbeddings

/-! Записка 61. §6. Действие на поле точки, фиксирующее координаты и все свободные столбцы. -/
namespace Septic.Motions
open Finset MvPolynomial IntermediateField Cardinal
open scoped Classical IntermediateField TensorProduct
variable {k M I J : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A : I × J → M} {z : I → M} {H : J → MvPolynomial I k} {j : J}

variable {F : Type} [Field F] [Algebra F k] [Algebra F (cutPoint k A z)]
    [IsScalarTower F k (cutPoint k A z)]

theorem Incident.free_motion (h : Incident H A z) (hj : aeval z (H j) ≠ 0)
    (hi : AlgebraicIndependent k A) (e : k ≃ₐ[F] k) :
    let N := cutPoint k A z
    ∃ σ : N ≃ₐ[F] N,
      (∀ a : k, σ (algebraMap k N a) = algebraMap k N (e a)) ∧
      (∀ i, σ (cutCoords k A z i) = cutCoords k A z i) ∧
      ∀ i q, q ≠ j → σ (cutMatrix k A z (i,q)) = cutMatrix k A z (i,q) := by
  intro N
  obtain ⟨σ,hs,hv⟩ := tuple_motion (h.exchange hj hi) (h.field_eq hj).symm e.toRingEquiv
  have hc (a : F) : σ (algebraMap F N a) = algebraMap F N a := by
    rw [IsScalarTower.algebraMap_apply F k N]
    exact (hs _).trans (congrArg (algebraMap k N) (e.commutes a))
  refine ⟨AlgEquiv.ofRingEquiv hc,hs,fun i => ?_,fun i q hq => ?_⟩
  · exact hv (i,j) (cutCoords k A z i) (by simp [exchangeColumn];rfl)
  exact hv (i,q) (cutMatrix k A z (i,q)) (by simp [exchangeColumn,hq];rfl)

omit [Fintype I] in
theorem Incident.fix_matrix {R : Type} [Field R] [Algebra R M]
    (h : Incident H A z) (hj : aeval z (H j) ≠ 0) (σ : M ≃ₐ[R] M)
    (hf : ∀ q, σ (aeval z (H q)) = aeval z (H q))
    (ha : ∀ i q, q ≠ j → σ (A (i,q)) = A (i,q)) :
    σ ∘ A = A := by
  apply h.same_matrix hj _ ha
  intro i
  have he := congrArg σ (h i)
  simpa only [map_sum,map_mul,hf,map_zero,Function.comp_apply] using he

end Septic.Motions
