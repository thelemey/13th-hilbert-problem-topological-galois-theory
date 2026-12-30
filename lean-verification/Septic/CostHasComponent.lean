import Septic.CostTensorComponent
import Septic.CostAlgebraicComponent

/-! Записка 60. §3. Устойчивое подполе из произвольной модели алгебры при нормальности исходного поля. -/
namespace Septic.Cost
open Torus Descent IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E L : IntermediateField k Ω}
    {d : ℕ} {C P : Type} [Field C] [Field P] [Algebra C P] [Algebra C E]
    [Algebra C Ω] [IsScalarTower C E Ω] {j : P →ₐ[C] Ω}

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem HasModel.component (h : HasModel C P E d)
    (hl : ∀ x, x ∈ L ↔ ∃ p, j p = x)
    (hn : ∀ s : Ω ≃ₐ[k] Ω, (∀ a ∈ E, s a = a) → ∀ z ∈ L, s z ∈ L) :
    ∃ T : IntermediateField k Ω, Component E L T d := by
  obtain ⟨B,hb,R,_,_,_,⟨e⟩⟩ := h
  have he := tensor_composite hl e
  obtain ⟨T,_,ht,_⟩ := algebraic_component B hb hn he
    (fun _ hx => small_algebraic (f:=(tensorEval E j).comp e.toAlgHom) hx)
  exact ⟨T,ht⟩

end Septic.Cost
