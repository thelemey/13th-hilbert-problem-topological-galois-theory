import Septic.CurveIndexLinearForms
import Septic.CurveIndexLinearNormalizeCut
import Septic.CurveIndexSurfaceIncidence

/-! Записка 04. §7, лемма 4. Отождествление матричной инцидентности с общим аффинным сечением. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix MvPolynomial IntermediateField
open scoped Classical Matrix
variable {k M I : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [DecidableEq I]
    {d : ℕ} {W : Matrix I I k} {q : Fin (d+1) → k} {x : I → M}
    {A : Fin (d+1) × (Option I ⊕ Fin (d+1)) → M}
variable {E : Type} [Field E] [Algebra E M] [Algebra k E] [IsScalarTower k E M]
    {a : Fin (d+1) × (Option I ⊕ Fin (d+1)) → E}

omit [DecidableEq I] in
theorem coefficients_map (a : Fin (d+1) × (Option I ⊕ Fin (d+1)) → E) (W : Matrix I I k)
    (q : Fin (d+1) → k) :
    cutCoefficients (algebraMap E M ∘ a) (changeMatrix M W) (algebraMap k M ∘ q) =
      algebraMap E M ∘ cutCoefficients a (changeMatrix E W) (algebraMap k E ∘ q) := by
  funext p
  rcases p with ⟨i,_|j⟩ <;>
    simp only [Function.comp_apply,cutCoefficients,cutShift,cutBlock,changeMatrix,
      Matrix.mul_apply,Matrix.of_apply,Matrix.map_apply,map_add,map_sum,map_mul,
      ← IsScalarTower.algebraMap_apply k E M]

theorem cut_affine (hi : AlgebraicIndependent k a) (hv : IsUnit W.det) (q : Fin (d+1) → k) :
    ∃ b : Fin (d+1) × Option I → E, AlgebraicIndependent k b ∧
      ∀ x : I → M, Meets (cutForms W q) (algebraMap E M ∘ a) x ↔
        affineSlice (algebraMap E M ∘ b) x := by
  let b := cutCoefficients a (changeMatrix E W) (algebraMap k E ∘ q)
  have he : AlgebraicIndependent k b := cut_independent hi (change_regular E hv)
    (fun i j => (⊥ : IntermediateField k E).algebraMap_mem (W i j))
    (fun i => (⊥ : IntermediateField k E).algebraMap_mem (q i))
  refine ⟨b,he,fun x => forall_congr' fun i => ?_⟩
  rw [cut_expand,coefficients_map]

end Septic.CurveIndex
