import Septic.StableAdjoin

/-! Записка 52. Ограничение автоморфизма общего надполя на композит при согласованном действии на двух полях. -/
namespace Septic.Ninety
open IntermediateField
open scoped Classical IntermediateField
variable {k P T Ω : Type} [Field k] [Field P] [Field T] [Field Ω] [Algebra k P]
    [Algebra k Ω] [Algebra P Ω] [IsScalarTower k P Ω]

theorem compositum_action (N : IntermediateField P Ω) (i : T →+* Ω)
    (gen : adjoin P (Set.range i) = N) (σ : Ω ≃+* Ω)
    (τ : P ≃ₐ[k] P) (γ : T ≃+* T)
    (hp : ∀ a, σ (algebraMap P Ω a) = algebraMap P Ω (τ a))
    (ht : ∀ a, σ (i a) = i (γ a)) :
    ∃ ν : N ≃ₐ[k] N, ∀ b : N, (ν b).val = σ b.val := by
  let L := N.restrictScalars k
  have hc (a : k) : σ (algebraMap k Ω a) = algebraMap k Ω a := by
    rw [IsScalarTower.algebraMap_apply k P Ω,hp,τ.commutes]
  let μ : Ω ≃ₐ[k] Ω := AlgEquiv.ofRingEquiv hc
  have hf (ρ : Ω ≃+* Ω) (u : P ≃ₐ[k] P) (v : T ≃+* T)
      (hu : ∀ a, ρ (algebraMap P Ω a) = algebraMap P Ω (u a))
      (hv : ∀ a, ρ (i a) = i (v a)) (x : Ω) (hx : x ∈ N) : ρ x ∈ N := by
    have hg : x ∈ adjoin P (Set.range i) := gen.symm ▸ hx
    refine adjoin_induction P (p:=fun y _ => ρ y ∈ N) ?_ ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨a,rfl⟩
      rw [hv]
      exact (show adjoin P (Set.range i) ≤ N from gen.le)
        (subset_adjoin P _ (Set.mem_range_self _))
    · intro a
      rw [hu]
      exact N.algebraMap_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact N.add_mem ha hb
    · intro a _ ha
      rw [map_inv₀]
      exact N.inv_mem ha
    · intro a b _ _ ha hb
      rw [map_mul]
      exact N.mul_mem ha hb
  have he : L.map μ.toAlgHom = L := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hf σ τ γ hp ht x hx
    · intro x hx
      refine ⟨σ.symm x,?_,σ.apply_symm_apply x⟩
      refine hf σ.symm τ.symm γ.symm ?_ ?_ x hx
      · intro a
        apply σ.injective
        rw [σ.apply_symm_apply,hp,τ.apply_symm_apply]
      · intro a
        apply σ.injective
        rw [σ.apply_symm_apply,ht,γ.apply_symm_apply]
  exact ⟨(L.equivMap μ.toAlgHom).trans (equivOfEq he),fun _ => rfl⟩

end Septic.Ninety
