import Septic.PriceScalarAutomorphism

/-! Записка 58. §4. Продолжение точного линейного действия группы. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
namespace Scalar
variable {k M : Type} [Field k] [Field M] [Algebra k M] {F E D : IntermediateField k M}
variable {P G : Type} [Field P] [Algebra k P] [Group G] {j : P →ₐ[k] M}
    {ρ : G →* (P ≃ₐ[k] P)} {n d : ℕ} {x : Fin n → P} {C : IntermediateField k M}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 95000

abbrev NewAction (G : Type) [Group G] (j : P →ₐ[k] M) (C : IntermediateField k M) :=
  G →* (joinField j C ≃ₐ[C] joinField j C)

def Extends (ρ : G →* (P ≃ₐ[k] P)) (σ : NewAction G j C) : Prop :=
  ∀ g a, σ g (intoJoin j C a) = intoJoin j C (ρ g a)

theorem action (j : P →ₐ[k] M) (C : IntermediateField k M) [Algebra.IsAlgebraic k C]
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (ρ : G →* (P ≃ₐ[k] P)) : ∃ σ : NewAction G j C, Extends ρ σ := by
  choose s hs using fun g => extend_aut j C hi ht (ρ g)
  refine ⟨{ toFun := s, map_one' := ?_, map_mul' := ?_ },hs⟩
  · apply unique_aut
    intro a
    rw [hs,map_one];rfl
  intro g h
  apply unique_aut
  intro a
  rw [hs,map_mul,AlgEquiv.mul_apply,AlgEquiv.mul_apply,hs,hs]

variable {σ : NewAction G j C}

theorem Extends.faithful (h : Extends ρ σ) (hu : Function.Injective ρ) :
    Function.Injective σ := by
  intro g b he
  apply hu
  apply AlgEquiv.ext
  intro a
  apply (intoJoin j C).injective
  change intoJoin j C (ρ g a) = intoJoin j C (ρ b a)
  rw [← h,← h,he]

theorem Extends.linear (h : Extends ρ σ) (hl : LinearAction ρ x) :
    LinearAction σ (intoJoin j C ∘ x) := by
  intro g i
  rw [Function.comp_apply,h g]
  have hh : intoJoin j C (ρ g (x i)) ∈
      (Submodule.span k (Set.range x)).map (intoJoin j C).toLinearMap :=
    Submodule.mem_map_of_mem (hl g i)
  rw [Submodule.map_span,← Set.range_comp] at hh
  exact Submodule.span_le_restrictScalars k C (Set.range (intoJoin j C ∘ x)) hh

end Scalar

end Septic.Price
