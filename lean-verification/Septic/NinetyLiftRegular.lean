import Septic.NinetyRegularAction

/-! Записка 52. Продолжение двух согласованных автоморфизмов на композит и в надполе. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField TensorProduct
variable {B E M N Ω : Type} [Field B] [Field E] [Field M] [Field N] [Field Ω]
    [Algebra B E] [Algebra E Ω] [Algebra B Ω] [IsScalarTower B E Ω] [Algebra B N]
    [Algebra B M] [Algebra E M]
    [Algebra M Ω] [IsScalarTower E M Ω] [IsScalarTower B M Ω]
    {D : IntermediateField B M} [Algebra D N] [IsScalarTower B D N]

theorem lift_regular [CharZero B] [Algebra.IsAlgebraic B N] [IsAlgClosed Ω]
    (hc : algebraicClosure B E = ⊥) (gen : adjoin E (D : Set M) = ⊤)
    (j : N →ₐ[D] Ω) (α : M ≃ₐ[E] M) (θ : N ≃ₐ[B] N)
    (he : ∀ a : D, j (θ (algebraMap D N a)) = algebraMap M Ω (α a)) :
    ∃ σ : Ω ≃ₐ[E] Ω, (∀ a, σ (algebraMap M Ω a) = algebraMap M Ω (α a)) ∧
      ∀ b, σ (j b) = j (θ b) := by
  obtain ⟨σ,hσ⟩ := regular_action hc (j.restrictScalars B) θ
  refine ⟨σ,?_,hσ⟩
  apply generated_fixed (σ.toRingEquiv.toRingHom.comp (algebraMap M Ω))
    ((algebraMap M Ω).comp α.toRingEquiv.toRingHom) gen
  · intro a
    change σ (algebraMap M Ω (algebraMap E M a)) = algebraMap M Ω (α (algebraMap E M a))
    rw [α.commutes,← IsScalarTower.algebraMap_apply E M Ω,σ.commutes]
  · intro a ha
    let d : D := ⟨a,ha⟩
    have hh : σ (j (algebraMap D N d)) = algebraMap M Ω (α d) := (hσ _).trans (he d)
    rw [j.commutes,IsScalarTower.algebraMap_apply D M Ω] at hh
    exact hh

end Septic.Ninety
