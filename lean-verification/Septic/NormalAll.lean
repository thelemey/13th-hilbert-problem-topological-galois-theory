import Septic.NormalDescent

/-! Записка 50. Нормальное поле, не содержащее L, допускает все перестановки над собой. -/
namespace Septic.Descent
open Finset
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField

variable {F : Type} [Field F] [Algebra F M] [IsGalois F M]
    {L N : IntermediateField F M} [IsGalois F L] [IsGalois F N]

theorem normal_all (ρ : A7 ≃* (L ≃ₐ[F] L)) (hn : ¬ L ≤ N) (g : L ≃ₐ[F] L) :
    ∃ σ : M ≃ₐ[F] M, (∀ x ∈ N, σ x = x) ∧ σ.restrictNormal L = g := by
  let f := ρ.symm.toMonoidHom.comp (AlgEquiv.restrictNormalHom (F := F) (K₁ := M) L)
  have hf : Function.Surjective f :=
    ρ.symm.surjective.comp (AlgEquiv.restrictNormalHom_surjective M)
  letI := simple_A7
  have hh : N.fixingSubgroup.Normal := inferInstance
  rcases (hh.map f hf).eq_bot_or_eq_top with h|h
  · exfalso
    apply hn
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup N,mem_fixedField_iff]
    intro σ hσ
    have hu : f σ = 1 := MonoidHom.mem_ker.mp (N.fixingSubgroup.map_eq_bot_iff.mp h hσ)
    have he : σ.restrictNormal L = 1 := ρ.symm.injective (hu.trans (map_one ρ.symm).symm)
    have ht := σ.restrictNormal_commutes L (⟨x,hx⟩ : L)
    rw [he] at ht
    exact ht.symm
  obtain ⟨σ,hσ,he⟩ : ρ.symm g ∈ N.fixingSubgroup.map f := h.symm ▸ Subgroup.mem_top _
  exact ⟨σ,(mem_fixingSubgroup_iff _ _).mp hσ,ρ.symm.injective he⟩

end Septic.Descent
