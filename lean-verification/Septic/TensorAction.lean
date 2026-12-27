import Septic.RegularTensor
import Mathlib.FieldTheory.Galois.Basic

/-! Записка 42, §§3–4. Одновременное действие на двух сомножителях
тензорного произведения, реализованного в поле T. -/
namespace Septic
open Module
open scoped TensorProduct

variable {C E M D T G : Type} [Field C] [Field E] [Field M] [Field D] [Field T]
    [Algebra C M] [Algebra C D] [Algebra M T]

theorem tensor_aut_ext [Algebra E T] (e : M ⊗[C] D ≃ₐ[M] T)
    {σ τ : T ≃ₐ[E] T} (h : ∀ a b, σ (e (a ⊗ₜ[C] b)) = τ (e (a ⊗ₜ[C] b))) : σ = τ := by
  apply AlgEquiv.ext
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  induction x with
  | zero => simp
  | tmul a b => exact h a b
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

theorem tensor_degree (e : M ⊗[C] D ≃ₐ[M] T) : finrank M T = finrank C D :=
  e.toLinearEquiv.finrank_eq.symm.trans finrank_baseChange

variable [Algebra C E] [Algebra E M] [IsScalarTower C E M]
    [Algebra E T] [IsScalarTower E M T]

theorem tensor_pair (e : M ⊗[C] D ≃ₐ[M] T) (α : M ≃ₐ[E] M) (β : D ≃ₐ[C] D) :
    ∃ γ : T ≃ₐ[E] T, ∀ a b, γ (e (a ⊗ₜ[C] b)) = e (α a ⊗ₜ[C] β b) := by
  let t := Algebra.TensorProduct.congr (α.restrictScalars C) β
  let r := (e.symm.toRingEquiv.trans t.toRingEquiv).trans e.toRingEquiv
  have hh (a : M) (b : D) : r (e (a ⊗ₜ[C] b)) = e (α a ⊗ₜ[C] β b) := by
    change e (t (e.symm (e _))) = _
    rw [e.symm_apply_apply]
    rfl
  have he (z : E) : r (algebraMap E T z) = algebraMap E T z := by
    rw [IsScalarTower.algebraMap_apply E M T,← e.commutes]
    change r (e (algebraMap E M z ⊗ₜ[C] (1 : D))) = _
    rw [hh,α.commutes,map_one]
    rfl
  exact ⟨AlgEquiv.ofRingEquiv he,hh⟩

theorem tensor_action [Group G] (e : M ⊗[C] D ≃ₐ[M] T)
    (α : G →* (M ≃ₐ[E] M)) (β : G →* (D ≃ₐ[C] D)) :
    ∃ γ : G →* (T ≃ₐ[E] T), ∀ g a b, γ g (e (a ⊗ₜ[C] b)) = e (α g a ⊗ₜ[C] β g b) := by
  choose v hv using fun g => tensor_pair e (α g) (β g)
  refine ⟨⟨⟨v,?_⟩,?_⟩,hv⟩
  · apply tensor_aut_ext e
    intro a b
    change v 1 _ = _
    rw [hv,map_one,map_one]
    rfl
  · intro g h
    apply tensor_aut_ext e
    intro a b
    change v (g*h) _ = v g (v h _)
    rw [hv,hv,hv,map_mul,map_mul]
    rfl

end Septic
