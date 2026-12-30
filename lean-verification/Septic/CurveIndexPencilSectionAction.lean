import Septic.CurveIndexPencilSection
import Septic.NinetyLabelDescent

/-! Записка 04. §7. Действие на поле сечения и его совместимость с действием на базе. -/
namespace Septic.CurveIndex
open Ninety IntermediateField Module
open scoped Classical IntermediateField
variable {k P N : Type} [Field k] [Field P] [Field N] [Algebra k P] [Algebra k N]
    [Algebra P N] {τ : A7 →* (P ≃ₐ[k] P)}
    {j : ℕ} {y : N} {w : Label → N}

theorem PencilSection.action (h : PencilSection τ j y w) (hi : Function.Injective τ) :
    ∃ γ : A7 →* (N ≃ₐ[k] N), Function.Injective γ ∧
      (∀ g a, γ g (algebraMap P N a) = algebraMap P N (τ g a)) ∧
      ∀ g a, γ g (w a) = w (g • a) := by
  choose v hv hw using h.lifts
  have he (σ ρ : N ≃ₐ[k] N)
      (hp : ∀ a, σ (algebraMap P N a) = ρ (algebraMap P N a))
      (hz : ∀ i, σ (w i) = ρ (w i)) : σ = ρ := by
    apply AlgEquiv.ext
    apply generated_fixed σ.toAlgHom.toRingHom ρ.toAlgHom.toRingHom h.gen hp
    rintro _ ⟨i,rfl⟩
    exact hz i
  have h₁ : v 1 = 1 := by
    apply he
    · intro a
      rw [hv,map_one]
      rfl
    · intro a
      rw [hw,one_smul]
      rfl
  have h₂ (g d : A7) : v (g*d) = v g * v d := by
    apply he
    · intro a
      rw [AlgEquiv.mul_apply,hv,hv,hv,map_mul,AlgEquiv.mul_apply]
    · intro a
      rw [AlgEquiv.mul_apply,hw,hw,hw,mul_smul]
  let γ : A7 →* (N ≃ₐ[k] N) := ⟨⟨v,h₁⟩,h₂⟩
  refine ⟨γ,?_,hv,hw⟩
  intro g d hgd
  apply hi
  apply AlgEquiv.ext
  intro a
  exact (algebraMap P N).injective ((hv g a).symm.trans
    ((DFunLike.congr_fun hgd _).trans (hv d a)))

variable {E : Type} [Field E] [Algebra E P] [Algebra E N] [IsScalarTower E P N]
    (α : A7 ≃* (P ≃ₐ[E] P))

theorem PencilSection.over_base (h : PencilSection τ j y w)
    (ht : ∀ g a, τ g a = α g a) :
    ∃ γ : A7 →* (N ≃ₐ[E] N), (∀ g a, γ g (algebraMap P N a) = algebraMap P N (α g a)) ∧
      ∀ g i, γ g (w i) = w (g • i) := by
  have hi : Function.Injective τ := by
    intro g d hgd
    apply α.injective
    apply AlgEquiv.ext
    intro x
    rw [← ht,← ht,hgd]
  obtain ⟨μ,_,hp,hw⟩ := h.action hi
  have hf (g : A7) (a : E) : μ g (algebraMap E N a) = algebraMap E N a := by
    rw [IsScalarTower.algebraMap_apply E P N,hp,ht,(α g).commutes]
  let v (g : A7) : N ≃ₐ[E] N := AlgEquiv.ofRingEquiv (f:=(μ g).toRingEquiv) (hf g)
  have he (g : A7) (x : N) : v g x = μ g x := rfl
  have h₁ : v 1 = 1 := by
    apply AlgEquiv.ext
    intro x
    rw [he,map_one]
    rfl
  have h₂ (g d : A7) : v (g*d) = v g * v d := by
    apply AlgEquiv.ext
    intro x
    rw [AlgEquiv.mul_apply,he,he,he,map_mul,AlgEquiv.mul_apply]
  exact ⟨⟨⟨v,h₁⟩,h₂⟩,fun g a => (hp g a).trans (congrArg (algebraMap P N) (ht g a)),hw⟩

end Septic.CurveIndex
