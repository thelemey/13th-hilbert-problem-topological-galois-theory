import Septic.CostTensorField
import Septic.CostCompositeControl

/-! Записка 60. §3. Композит с большим полем восстанавливает ровно выбранную компоненту тензорного произведения. -/
namespace Septic.Cost
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
open Torus Descent IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E L : IntermediateField k Ω}
    {B : Type} [Field B] [Algebra k B] [Algebra B E] [Algebra B Ω]
    [IsScalarTower k B Ω] [IsScalarTower B E Ω] {d : ℕ} {R : Type} [CommRing R] [Algebra B R]
    [Module.Finite B R] {f : E ⊗[B] R →ₐ[E] Ω}
variable {C P : Type} [Field C] [Field P] [Algebra C P] [Algebra C E]
    [Algebra C Ω] [IsScalarTower C E Ω] {j : P →ₐ[C] Ω}

theorem tensor_inside (hl : ∀ x, x ∈ L ↔ ∃ p, j p = x)
    (z : E ⊗[C] P) : tensorEval E j z ∈ E ⊔ L := by
  induction z with
  | zero => rw [map_zero];exact zero_mem _
  | add z w hz hw => rw [map_add];exact add_mem hz hw
  | tmul a p =>
    rw [tensorEval_tmul]
    exact mul_mem ((show E ≤ E ⊔ L from le_sup_left) a.property)
      ((show L ≤ E ⊔ L from le_sup_right) ((hl _).mpr ⟨p,rfl⟩))

theorem tensor_composite (hl : ∀ x, x ∈ L ↔ ∃ p, j p = x)
    (e : E ⊗[B] R ≃ₐ[E] E ⊗[C] P) :
    E ⊔ imageField ((tensorEval E j).comp e.toAlgHom) = E ⊔ L := by
  let f := (tensorEval E j).comp e.toAlgHom
  apply le_antisymm
  · apply sup_le le_sup_left
    intro x hx
    obtain ⟨b,rfl⟩ := mem_image.mp hx
    exact tensor_inside hl (e ((1:E) ⊗ₜ[B] b))
  apply sup_le le_sup_left
  intro x hx
  obtain ⟨p,rfl⟩ := (hl _).mp hx
  have he := tensor_spans (f:=f) (e.symm ((1:E) ⊗ₜ[C] p))
  change tensorEval E j (e (e.symm _)) ∈ E ⊔ imageField f at he
  rwa [e.apply_symm_apply,tensorEval_tmul,map_one,one_mul] at he

theorem tensor_component (hl : ∀ x, x ∈ L ↔ ∃ p, j p = x)
    (e : E ⊗[B] R ≃ₐ[E] E ⊗[C] P) (hb : Algebra.trdeg k B ≤ d)
    (hs : ∀ s : Ω ≃ₐ[k] Ω, (∀ a ∈ E, s a = a) → ∀ b : R, ∃ c : R,
      s (tensorEval E j (e ((1:E) ⊗ₜ[B] b))) = tensorEval E j (e ((1:E) ⊗ₜ[B] c))) :
    Component E L (imageField ((tensorEval E j).comp e.toAlgHom)) d := by
  refine ⟨(image_dimension _).le.trans hb,tensor_composite hl e,?_⟩
  intro s ha x hx
  obtain ⟨b,rfl⟩ := mem_image.mp hx
  obtain ⟨c,hc⟩ := hs s ha b
  exact mem_image.mpr ⟨c,hc.symm⟩

end Septic.Cost
