import Septic.CostTensorComponent

/-! Записка 60. §3. Для эквивариантной модели устойчив уже сам образ малой алгебры. -/
namespace Septic.Cost
open Torus Descent IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E L : IntermediateField k Ω}
    {B : Type} [Field B] [Algebra k B] [Algebra B E] [Algebra B Ω]
    [IsScalarTower k B Ω] [IsScalarTower B E Ω] {d : ℕ} {R : Type} [CommRing R] [Algebra B R]
    [Module.Finite B R] {f : E ⊗[B] R →ₐ[E] Ω}
variable {C P : Type} [Field C] [Field P] [Algebra C P] [Algebra C E]
    [Algebra C Ω] [IsScalarTower C E Ω] {j : P →ₐ[C] Ω}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000

theorem tensor_transport (s : Ω ≃ₐ[k] Ω) (hs : ∀ a ∈ E, s a = a)
    (a : P ≃ₐ[C] P) (ha : ∀ b, s (j b) = j (a b)) (z : E ⊗[C] P) :
    s (tensorEval E j z) = tensorEval E j
      (Algebra.TensorProduct.map (AlgHom.id E E) a.toAlgHom z) := by
  induction z with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add z w hz hw => rw [map_add,map_add,hz,hw,map_add,map_add]
  | tmul e b =>
    rw [tensorEval_tmul,map_mul,hs (algebraMap E Ω e) e.property,ha,Algebra.TensorProduct.map_tmul,tensorEval_tmul]
    rfl

theorem equivariant_image {G : Type} (a : G → (P ≃ₐ[C] P)) (β : G → (R ≃ₐ[B] R))
    (hl : ∀ x, x ∈ L ↔ ∃ p, j p = x)
    (e : E ⊗[B] R ≃ₐ[E] E ⊗[C] P) (hb : Algebra.trdeg k B ≤ d)
    (hr : ∀ s : Ω ≃ₐ[k] Ω, (∀ z ∈ E, s z = z) → ∃ g, ∀ b, s (j b) = j (a g b))
    (he : ∀ g z, e (Algebra.TensorProduct.map (AlgHom.id E E) (β g).toAlgHom z) =
      Algebra.TensorProduct.map (AlgHom.id E E) (a g).toAlgHom (e z)) :
    Component E L (imageField ((tensorEval E j).comp e.toAlgHom)) d := by
  apply tensor_component hl e hb
  intro s hs b
  obtain ⟨g,hg⟩ := hr s hs
  refine ⟨β g b,?_⟩
  rw [tensor_transport s hs (a g) hg,← he,Algebra.TensorProduct.map_tmul]
  rfl

end Septic.Cost
