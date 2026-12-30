import Septic.MotionsBaseChangePoint
import Septic.MotionsParameterAction

/-! Записка 61. §6. Ограничение отдельного продолжения на поле коэффициентов точки. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField
variable {k E M I G : Type} [Field k] [Field E] [Field M] [Group G]
    [Algebra k E] [Algebra E M] {z : I → M}

theorem stable_point {σ : M ≃+* M} {u : E ≃+* E}
    (hs : ∀ a, σ (algebraMap E M a) = algebraMap E M (u a))
    (hz : ∀ i, σ (z i) = z i) : ∀ x ∈ adjoin E (Set.range z), σ x ∈ adjoin E (Set.range z) := by
  let D := adjoin E (Set.range z)
  intro x hx
  refine adjoin_induction E (p:=fun a _ => σ a ∈ D) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    rw [hz]
    exact subset_adjoin E _ (Set.mem_range_self i)
  · intro a
    rw [hs]
    exact D.algebraMap_mem _
  · intro a b _ _ ha hb;rw [map_add];exact add_mem ha hb
  · intro a _ ha;rw [map_inv₀];exact inv_mem ha
  · intro a b _ _ ha hb;rw [map_mul];exact mul_mem ha hb

theorem restrict_to_point (σ : M ≃+* M) (u : E ≃+* E)
    (hs : ∀ a, σ (algebraMap E M a) = algebraMap E M (u a)) (hz : ∀ i, σ (z i) = z i) :
    let D := adjoin E (Set.range z)
    ∃ r : D ≃+* D, (∀ a, r (algebraMap E D a) = algebraMap E D (u a)) ∧
      ∀ i, r (innerPoint E z i) = innerPoint E z i := by
  intro D
  have ht (a : E) : σ.symm (algebraMap E M a) = algebraMap E M (u.symm a) := by
    apply σ.injective
    rw [σ.apply_symm_apply,hs,u.apply_symm_apply]
  have hw (i : I) : σ.symm (z i) = z i := by
    apply σ.injective
    rw [σ.apply_symm_apply,hz]
  let r : D ≃+* D := {
    toFun := fun a => ⟨σ a,stable_point hs hz _ a.property⟩
    invFun := fun a => ⟨σ.symm a,stable_point ht hw _ a.property⟩
    left_inv := fun a => Subtype.ext (σ.symm_apply_apply _)
    right_inv := fun a => Subtype.ext (σ.apply_symm_apply _)
    map_mul' := fun a b => Subtype.ext (map_mul σ _ _)
    map_add' := fun a b => Subtype.ext (map_add σ _ _) }
  exact ⟨r,fun a => Subtype.ext (hs a),fun i => Subtype.ext (hz i)⟩

end Septic.Motions
