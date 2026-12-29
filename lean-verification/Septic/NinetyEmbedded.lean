import Septic.NinetyStep

/-! Записка 52. Универсальная форма ступени с выбранным вложением в любое алгебраически замкнутое надполе. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k B P : Type} [Field k] [Field B] [Field P] [Algebra k B] [Algebra B P]
    [Algebra k P] [IsScalarTower k B P] {α : A7 ≃* (P ≃ₐ[B] P)}

theorem Step.embedded (h : Step k α) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra P Ω] :
    ∃ (N : Type) (_ : Field N) (_ : Algebra P N) (_ : Algebra B N)
      (_ : IsScalarTower B P N) (_ : Algebra k N) (_ : IsScalarTower k B N)
      (_ : IsScalarTower k P N) (_ : FiniteDimensional P N) (j : N →ₐ[P] Ω)
      (R : IntermediateField B N) (θ : A7 ≃* (N ≃ₐ[R] N))
      (l : k) (w : Label → N) (s : labelField k w),
      finrank B R = 90 ∧ MeetInBase B P R N ∧
      adjoin R (Set.range (algebraMap P N)) = ⊤ ∧
      (∀ g a, θ g (algebraMap P N a) = algebraMap P N (α g a)) ∧
      (∀ g i, θ g (w i) = w (g • i)) ∧ Model l s (labelIn k w) ∧
      Function.Injective j := by
  obtain ⟨N,R,θ,l,w,s,hd,hn,hm,hg,_,hθ,hw,_,m,_⟩ := h
  letI : FiniteDimensional P N := finite_of_finrank_pos (by rw [hn]; decide)
  letI : IsScalarTower k B N := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k P N, IsScalarTower.algebraMap_apply B P N,
      ← IsScalarTower.algebraMap_apply k B P]
  let j : N →ₐ[P] Ω := IsAlgClosed.lift
  exact ⟨N,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,j,R,θ,l,w,s,hd,hm,hg,hθ,hw,m,j.injective⟩

end Septic.Ninety
