import Septic.NinetyLabelSection

/-! Записка 52. Единственность продолжений по порождающим, групповое действие и точная кривая. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k P N : Type} [Field k] [Field P] [Field N] [Algebra k P] [Algebra k N]
    [Algebra P N] {τ : A7 →* (P ≃ₐ[k] P)}
    {l : k} {y : N} {w : Label → N}

theorem LabelSection.action (h : LabelSection τ l y w) (hi : Function.Injective τ) :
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

theorem LabelSection.curve [IsAlgClosed k] (h : LabelSection τ l y w) :
    ∃ s : labelField k w, s.val = y ∧ Model l s (labelIn k w) := by
  refine model_inside h.parameter h.inj h.values (fun g => ?_)
  obtain ⟨ν,_,hν⟩ := h.lifts g
  exact ⟨ν,hν⟩

end Septic.Ninety
