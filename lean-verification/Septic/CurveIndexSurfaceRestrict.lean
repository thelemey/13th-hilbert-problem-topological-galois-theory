import Septic.MotionsPointAction

/-! Записка 04. §7. Ограничение автоморфизма, переставляющего координаты точки. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open IntermediateField Motions
open scoped Classical IntermediateField
variable {C₀ E M I G : Type} [Field C₀] [Field E] [Field M] [Group G]
    [Algebra C₀ E] [Algebra E M] [Algebra C₀ M] [IsScalarTower C₀ E M]
    {x : I → M} {σ : E ≃ₐ[C₀] E} {τ : M ≃ₐ[C₀] M} {π : Equiv.Perm I}

omit [IsScalarTower C₀ E M] in
theorem permuted_mem (hs : ∀ a, τ (algebraMap E M a) = algebraMap E M (σ a))
    (hx : ∀ i, τ (x i) = x (π i)) :
    ∀ a ∈ adjoin E (Set.range x), τ a ∈ adjoin E (Set.range x) := by
  let D := adjoin E (Set.range x)
  intro a ha
  refine adjoin_induction E (p:=fun z _ => τ z ∈ D) ?_ ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i,rfl⟩
    rw [hx]
    exact subset_adjoin E _ (Set.mem_range_self _)
  · intro l
    rw [hs]
    exact D.algebraMap_mem _
  · intro a b _ _ h₁ h₂;rw [map_add];exact add_mem h₁ h₂
  · intro a _ h;rw [map_inv₀];exact inv_mem h
  · intro a b _ _ h₁ h₂;rw [map_mul];exact mul_mem h₁ h₂

theorem restrict_permuted (hs : ∀ a, τ (algebraMap E M a) = algebraMap E M (σ a))
    (hx : ∀ i, τ (x i) = x (π i)) :
    let D := adjoin E (Set.range x)
    ∃ r : D ≃ₐ[C₀] D, (∀ a, r (algebraMap E D a) = algebraMap E D (σ a)) ∧
      ∀ i, r (innerPoint E x i) = innerPoint E x (π i) := by
  intro D
  let T := D.restrictScalars C₀
  have ht (a : E) : τ.symm (algebraMap E M a) = algebraMap E M (σ.symm a) := by
    apply τ.injective
    rw [τ.apply_symm_apply,hs,σ.apply_symm_apply]
  have hw (i : I) : τ.symm (x i) = x (π.symm i) := by
    apply τ.injective
    rw [τ.apply_symm_apply,hx,π.apply_symm_apply]
  have he : T.map τ.toAlgHom = T := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact permuted_mem hs hx a ha
    intro hz
    exact ⟨τ.symm z,permuted_mem ht hw z hz,τ.apply_symm_apply z⟩
  exact ⟨(T.equivMap τ.toAlgHom).trans (equivOfEq he),fun a => Subtype.ext (hs a),
    fun i => Subtype.ext (hx i)⟩

end Septic.CurveIndex
