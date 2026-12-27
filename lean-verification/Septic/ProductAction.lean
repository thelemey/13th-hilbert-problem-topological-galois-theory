import Septic.DiagonalModel
import Septic.ProductInside

/-! Записка 42, формула (2). Действие прямого произведения на MD.
Независимые автоморфизмы двух сомножителей действуют точно. -/
namespace Septic
open Module IntermediateField
open scoped TensorProduct

variable {C E K M D T : Type} [Field C] [Field E] [Field K] [Field M] [Field D] [Field T]
    [Algebra C M] [Algebra C D] [Algebra M T]

theorem tensor_right_injective (e : M ⊗[C] D ≃ₐ[M] T) :
    Function.Injective (fun b : D => e ((1 : M) ⊗ₜ[C] b)) :=
  e.injective.comp (Algebra.TensorProduct.includeRight : D →ₐ[C] M ⊗[C] D).injective

variable [Algebra C E] [Algebra E M] [IsScalarTower C E M]
    [Algebra E T] [IsScalarTower E M T]
    [Algebra C K] [Algebra K D] [IsScalarTower C K D]

theorem product_action (K : Type) [Field K] [Algebra C K] [Algebra K D]
    [IsScalarTower C K D] (e : M ⊗[C] D ≃ₐ[M] T) :
    ∃ γ : ((M ≃ₐ[E] M) × (D ≃ₐ[K] D)) →* (T ≃ₐ[E] T),
      Function.Injective γ ∧
      ∀ g a b, γ g (e (a ⊗ₜ[C] b)) = e (g.1 a ⊗ₜ[C] g.2 b) := by
  obtain ⟨β,_,hb⟩ := restrict_constants (C := C) (MulEquiv.refl (D ≃ₐ[K] D))
  obtain ⟨γ,hγ⟩ := tensor_action e
    (MonoidHom.fst (M ≃ₐ[E] M) (D ≃ₐ[K] D)) (β.comp (MonoidHom.snd _ _))
  have hh (g : (M ≃ₐ[E] M) × (D ≃ₐ[K] D)) (a : M) (b : D) :
      γ g (e (a ⊗ₜ[C] b)) = e (g.1 a ⊗ₜ[C] g.2 b) := by
    exact (hγ g a b).trans (congrArg (fun z => e (g.1 a ⊗ₜ[C] z)) (hb g.2 b))
  refine ⟨γ,?_,hh⟩
  intro g h he
  apply Prod.ext
  · apply AlgEquiv.ext
    intro a
    have hu := (hh g a 1).symm.trans ((DFunLike.congr_fun he _).trans (hh h a 1))
    rw [map_one,map_one] at hu
    apply (algebraMap M T).injective
    exact (e.commutes _).symm.trans (hu.trans (e.commutes _))
  · apply AlgEquiv.ext
    intro b
    have hu := (hh g 1 b).symm.trans ((DFunLike.congr_fun he _).trans (hh h 1 b))
    rw [map_one,map_one] at hu
    exact tensor_right_injective e hu

variable [Algebra C T] [IsScalarTower C M T]

def rightBase (K : Type) [Field K] [Algebra C K] [Algebra K D] [IsScalarTower C K D]
    (e : M ⊗[C] D ≃ₐ[M] T) : K →ₐ[C] T :=
  (e.restrictScalars C).toAlgHom.comp
    (Algebra.TensorProduct.includeRight.comp (IsScalarTower.toAlgHom C K D))

omit [Algebra E M] [IsScalarTower C E M] [IsScalarTower E M T] in
theorem rightBase_degree [CharZero C] [FiniteDimensional C K] [IsScalarTower C E T]
    (hc : algebraicClosure C E = ⊥) (e : M ⊗[C] D ≃ₐ[M] T) :
    finrank E (adjoin E (Set.range (rightBase K e))) = finrank C K := by
  obtain ⟨B,u,hb,_⟩ := tensor_inside hc (rightBase K e)
  rw [← hb]
  exact tensor_degree u

end Septic
