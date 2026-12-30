import Septic.PriceSource
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Записка 58. §4. Система независимых координат после замены констант. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
namespace Scalar
variable {k M : Type} [Field k] [Field M] [Algebra k M] {F E D : IntermediateField k M}
variable {P G : Type} [Field P] [Algebra k P] [Group G] {j : P →ₐ[k] M}
    {ρ : G →* (P ≃ₐ[k] P)} {n d : ℕ} {x : Fin n → P} {C : IntermediateField k M}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 95000

theorem coordinates (ht : generated k x = ⊤) (j : P →ₐ[k] M) (C : IntermediateField k M) :
    generated C (j ∘ x) = joinField j C := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro a ⟨i,rfl⟩
    exact subset_adjoin C (Set.range j) (Set.mem_range_self (x i))
  have hl : generated k x ≤ ((generated C (j ∘ x)).restrictScalars k).comap j := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_adjoin C (Set.range (j ∘ x)) (Set.mem_range_self i)
  rw [ht] at hl
  apply adjoin_le_iff.mpr
  rintro _ ⟨b,rfl⟩
  exact hl (show b ∈ (⊤ : IntermediateField k P) from trivial)

theorem coordinates_top (ht : generated k x = ⊤) (j : P →ₐ[k] M) (C : IntermediateField k M) :
    generated C (intoJoin j C ∘ x) = ⊤ := by
  apply IntermediateField.map_injective (joinField j C).val
  unfold generated
  rw [adjoin_map,← Set.range_comp]
  change generated C (j ∘ x) = _
  rw [coordinates ht]
  ext a
  exact ⟨fun ha => ⟨⟨a,ha⟩,trivial,rfl⟩,by rintro ⟨b,_,rfl⟩;exact b.property⟩

theorem coordinates_free [Algebra.IsAlgebraic k C] (hi : AlgebraicIndependent k x)
    (j : P →ₐ[k] M) :
    AlgebraicIndependent C (intoJoin j C ∘ x) :=
  ((intoJoin j C).algebraicIndependent_iff (intoJoin j C).injective |>.mpr hi).extendScalars C

theorem rational_equiv {y z : Fin n → M} (hy : AlgebraicIndependent k y)
    (hz : AlgebraicIndependent k z) (ht : generated k y = ⊤) (hu : generated k z = ⊤) :
    ∃ σ : M ≃ₐ[k] M, ∀ i, σ (y i) = z i := by
  let a := (hy.aevalEquivField.trans (equivOfEq ht)).trans IntermediateField.topEquiv
  let b := (hz.aevalEquivField.trans (equivOfEq hu)).trans IntermediateField.topEquiv
  refine ⟨a.symm.trans b,fun i => ?_⟩
  let p := MvPolynomial.X (R:=k) i
  let w := algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) p
  have ha : a w = y i :=
    (hy.aevalEquivField_algebraMap_apply_coe p).trans (MvPolynomial.aeval_X _ _)
  have hb : b w = z i :=
    (hz.aevalEquivField_algebraMap_apply_coe p).trans (MvPolynomial.aeval_X _ _)
  change b (a.symm (y i)) = z i
  rw [← ha,a.symm_apply_apply,hb]

end Scalar

end Septic.Price
