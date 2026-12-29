import Septic.GaloisLists
import Septic.ProductInside

/-! Записка 51. На регулярном композите независимо продолжаются действие на метках и действие на константах. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField TensorProduct
variable {K F M T : Type} [Field K] [Field F] [Field M] [Field T]
    [Algebra K F] [Algebra K M] [Algebra K T] [Algebra M T] [Algebra F T]
    [IsScalarTower K M T] [IsScalarTower K F T] [Algebra.IsAlgebraic K F]
    {X : Label → M} (hg : adjoin M (Set.range (algebraMap F T)) = ⊤)
include hg
variable [CharZero K] (hr : algebraicClosure K M = ⊥)
include hr

theorem scalar_extension_action (α : M ≃ₐ[K] M) (β : F ≃ₐ[K] F) :
    ∃ γ : T ≃ₐ[K] T, (∀ a, γ (algebraMap M T a) = algebraMap M T (α a)) ∧
      ∀ b, γ (algebraMap F T b) = algebraMap F T (β b) := by
  obtain ⟨U,e,hu,he⟩ := tensor_inside hr (IsScalarTower.toAlgHom K F T)
  have he' : U = ⊤ := hu.trans hg
  clear hu
  subst U
  let f : M ⊗[K] F ≃ₐ[M] T := e.trans IntermediateField.topEquiv
  obtain ⟨γ,hγ⟩ := tensor_pair f α β
  have hh (a : M) (b : F) : γ (algebraMap M T a*algebraMap F T b) =
      algebraMap M T (α a)*algebraMap F T (β b) := by
    have hu (x : M) (y : F) : f (x ⊗ₜ[K] y) = algebraMap M T x*algebraMap F T y := he x y
    rw [← hu,hγ,hu]
  exact ⟨γ,fun a => by simpa only [map_one,mul_one] using hh a 1,
    fun b => by simpa only [map_one,one_mul] using hh 1 b⟩

theorem scalar_extension_moves (h : Moves K X) : Moves F (algebraMap M T ∘ X) := by
  intro g
  obtain ⟨α,hα⟩ := h g
  obtain ⟨γ,ha,hb⟩ := scalar_extension_action hg hr α (AlgEquiv.refl : F ≃ₐ[K] F)
  have he : ∀ b : F, γ.toRingEquiv (algebraMap F T b) = algebraMap F T b := hb
  refine ⟨AlgEquiv.ofRingEquiv he,fun i => ?_⟩
  change γ (algebraMap M T (X i)) = algebraMap M T (X (g • i))
  rw [ha,hα]

theorem scalar_extension_descends (X : Label → M) : Descends K F (algebraMap M T ∘ X) := by
  intro β
  obtain ⟨γ,ha,hb⟩ := scalar_extension_action hg hr (AlgEquiv.refl : M ≃ₐ[K] M) β
  exact ⟨γ.toRingEquiv,hb,fun i => ha (X i)⟩

end Septic.Parameters
