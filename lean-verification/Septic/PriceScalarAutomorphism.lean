import Septic.PriceScalarCoordinates

/-! Записка 58. §4. Единственное продолжение автоморфизма на композит с константами. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
namespace Scalar
variable {k M : Type} [Field k] [Field M] [Algebra k M] {F E D : IntermediateField k M}
variable {P G : Type} [Field P] [Algebra k P] [Group G] {j : P →ₐ[k] M}
    {ρ : G →* (P ≃ₐ[k] P)} {n d : ℕ} {x : Fin n → P} {C : IntermediateField k M}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 95000

theorem unique_aut {σ τ : joinField j C ≃ₐ[C] joinField j C}
    (h : ∀ a : P, σ (intoJoin j C a) = τ (intoJoin j C a)) : σ = τ := by
  apply AlgEquiv.ext
  intro b
  have hh : adjoin C (Set.range (intoJoin j C)) = ⊤ := by
    apply IntermediateField.map_injective (joinField j C).val
    rw [adjoin_map,← Set.range_comp]
    change joinField j C = _
    ext z
    exact ⟨fun hz => ⟨⟨z,hz⟩,trivial,rfl⟩,by rintro ⟨w,_,rfl⟩;exact w.property⟩
  have hb : b ∈ adjoin C (Set.range (intoJoin j C)) := by rw [hh];trivial
  induction hb using adjoin_induction with
  | mem a ha => obtain ⟨w,rfl⟩ := ha;exact h w
  | algebraMap a => rw [σ.commutes,τ.commutes]
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
  | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  | inv a _ ha => rw [map_inv₀,map_inv₀,ha]

theorem extend_aut (j : P →ₐ[k] M) (C : IntermediateField k M) [Algebra.IsAlgebraic k C]
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤) (τ : P ≃ₐ[k] P) :
    ∃ σ : joinField j C ≃ₐ[C] joinField j C, ∀ b : P,
      σ (intoJoin j C b) = intoJoin j C (τ b) := by
  have hi' : AlgebraicIndependent k (τ.toAlgHom ∘ x) :=
    (τ.toAlgHom.algebraicIndependent_iff τ.injective).mpr hi
  have ht' : generated k (τ.toAlgHom ∘ x) = ⊤ := by
    change adjoin k (Set.range (τ.toAlgHom ∘ x)) = ⊤
    rw [Set.range_comp,← adjoin_map,show adjoin k (Set.range x) = ⊤ from ht,
      ← AlgHom.fieldRange_eq_map]
    exact AlgEquiv.fieldRange_eq_top _
  obtain ⟨σ,hσ⟩ := rational_equiv (coordinates_free (C:=C) hi j)
    (coordinates_free (C:=C) hi' j) (coordinates_top ht j C) (coordinates_top ht' j C)
  let a := (σ.restrictScalars k).toAlgHom.comp (intoJoin j C)
  let b := (intoJoin j C).comp τ.toAlgHom
  refine ⟨σ,fun w => ?_⟩
  change a w = b w
  have hw : w ∈ adjoin k (Set.range x) := by rw [show adjoin k (Set.range x) = ⊤ from ht];trivial
  induction hw using adjoin_induction with
  | mem z hz => obtain ⟨i,rfl⟩ := hz;exact hσ i
  | algebraMap z => rw [a.commutes,b.commutes]
  | add z t _ _ ha hb => rw [map_add,map_add,ha,hb]
  | mul z t _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  | inv z _ ha => rw [map_inv₀,map_inv₀,ha]

end Scalar

end Septic.Price
