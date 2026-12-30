import Septic.PriceScalarAction
import Septic.PriceScalarDegree
import Septic.PriceAmbientRestriction

/-! Записка 58. §4. Неподвижное поле после замены констант. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
namespace Scalar
variable {k M : Type} [Field k] [Field M] [Algebra k M] {F E D : IntermediateField k M}
variable {P G : Type} [Field P] [Algebra k P] [Group G] {j : P →ₐ[k] M}
    {ρ : G →* (P ≃ₐ[k] P)} {n d : ℕ} {x : Fin n → P} {C : IntermediateField k M}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 95000
variable {σ : NewAction G j C}

def previous (u : M ≃ₐ[scalar C E] M) : M ≃ₐ[E] M :=
  AlgEquiv.ofRingEquiv (f:=u.toRingEquiv) fun a =>
    u.commutes (⟨a.val,subset_adjoin C (E : Set M) a.property⟩ : scalar C E)

theorem Extends.induced (h : Extends ρ σ) {g : G}
    (u : M ≃ₐ[scalar C E] M) (hu : ∀ a, previous u (j a) = j (ρ g a)) :
    ∀ a : joinField j C, u a.val = (σ g a).val := by
  let f := (u.restrictScalars C).toAlgHom.comp (joinField j C).val
  let b := (joinField j C).val.comp (σ g).toAlgHom
  intro a
  change f a = b a
  have hh : adjoin C (Set.range (intoJoin j C)) = ⊤ := by
    apply IntermediateField.map_injective (joinField j C).val
    rw [adjoin_map,← Set.range_comp]
    change joinField j C = _
    ext z
    exact ⟨fun hz => ⟨⟨z,hz⟩,trivial,rfl⟩,by rintro ⟨w,_,rfl⟩;exact w.property⟩
  have ha : a ∈ adjoin C (Set.range (intoJoin j C)) := by rw [hh];trivial
  induction ha using adjoin_induction with
  | mem z hz =>
    obtain ⟨p,rfl⟩ := hz
    change previous u (j p) = (σ g (intoJoin j C p)).val
    rw [hu,h]
    rfl
  | algebraMap a => rw [f.commutes,b.commutes]
  | add z t _ _ ha hb => rw [map_add,map_add,ha,hb]
  | mul z t _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  | inv z _ ha => rw [map_inv₀,map_inv₀,ha]

theorem Extends.fixed [CharZero M] [IsAlgClosed M] [Finite G]
    (h : Extends ρ σ) (hu : Function.Injective ρ) :
    base σ (joinField j C).val = scalar C (base ρ j) := by
  apply le_antisymm
  · obtain ⟨π,hπ⟩ := ambient_permutation (j:=j) hu le_rfl
    rintro a ⟨b,hb,rfl⟩
    apply fixed_over
    intro u
    exact (h.induced u (hπ (previous u)) b).trans (congrArg Subtype.val
      ((mem_fixedField_iff _ _).mp hb _ ⟨π (previous u),rfl⟩))
  apply adjoin_le_iff.mpr
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨intoJoin j C a,(mem_fixedField_iff _ _).mpr ?_,rfl⟩
  rintro _ ⟨g,rfl⟩
  rw [h,(mem_fixedField_iff _ _).mp ha _ ⟨g,rfl⟩]

end Scalar

end Septic.Price
