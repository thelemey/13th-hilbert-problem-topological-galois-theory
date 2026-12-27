import Septic.OrbitEmbedding

/-! Записка 43, §6. Перенос диагонали и орбиты в башню
промежуточных полей внутри Ω. -/
namespace Septic
open IntermediateField Module Curve

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}
    {T : Type} [Field T] [Algebra E T] [Algebra T Ω] [IsScalarTower E T Ω]

theorem inside_degree {E T : Type} [Field E] [Field T] [Algebra E T]
    (Ω : Type) [Field Ω] [Algebra E Ω] [Algebra T Ω]
    [IsScalarTower E T Ω] (R : IntermediateField E T) :
    finrank E (inside Ω R) = finrank E R :=
  (R.equivMap (IsScalarTower.toAlgHom E T Ω)).toLinearEquiv.finrank_eq.symm

variable [Algebra (stageField L E) T] [IsScalarTower (stageField L E) T Ω]

theorem stage_inside_range (R : IntermediateField E T) :
    ∀ z ∈ stageField L ((inside Ω R).restrictScalars k), z ∈ Set.range (algebraMap T Ω) := by
  let F := (inside Ω R).restrictScalars k
  intro z hz
  refine adjoin_induction F (p := fun y _ => y ∈ Set.range (algebraMap T Ω))
    ?_ ?_ ?_ ?_ ?_ hz
  · intro y hy
    let a : stageField L E := ⟨y,subset_adjoin E (L : Set Ω) hy⟩
    exact ⟨algebraMap (stageField L E) T a,
      (IsScalarTower.algebraMap_apply (stageField L E) T Ω a).symm⟩
  · intro a
    obtain ⟨u,_,hu⟩ := (show (a : Ω) ∈ inside Ω R from a.property)
    exact ⟨u,hu⟩
  · rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,map_add _ _ _⟩
  · rintro _ _ ⟨a,rfl⟩
    exact ⟨a⁻¹,map_inv₀ _ _⟩
  · rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a*b,map_mul _ _ _⟩

theorem inside_orbit {x : Label → L} (hx : Function.Injective x)
    (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E))
    (hπ : PermutesSeven π (stageValue L E ∘ x)) (R : IntermediateField E T) [IsGalois R T]
    (τ : A7 ≃* (T ≃ₐ[R] T)) (hτ : ∀ g z, τ g (algebraMap (stageField L E) T z) =
      algebraMap (stageField L E) T (π g z))
    {y : Label → T} (hy : PermutesSeven τ y) (hi : Function.Injective y) :
    let F := (inside Ω R).restrictScalars k
    ∀ (σ : A7 ≃* (stageField L F ≃ₐ[F] stageField L F)),
      PermutesSeven σ (stageValue L F ∘ x) →
      ∃ z : Label → stageField L F, PermutesSeven σ z ∧ Function.Injective z ∧
        ∀ i, (z i : Ω) = algebraMap T Ω (y i) := by
  intro F σ hσ
  let f : R →+* F := (R.equivMap (IsScalarTower.toAlgHom E T Ω)).toRingEquiv.toRingHom
  let u := algebraMap (stageField L E) T ∘ (stageValue L E ∘ x)
  have hu : PermutesSeven τ u := by
    intro g i
    dsimp only [u,Function.comp_apply]
    rw [hτ]
    exact congrArg (algebraMap (stageField L E) T) (hπ g i)
  apply orbit_embedding τ σ hu hσ hy
    ((algebraMap (stageField L E) T).injective.comp (stage_injective E hx)) hi
    f rfl (IsScalarTower.toAlgHom R T Ω) (stageField L F).val
  intro i
  exact IsScalarTower.algebraMap_apply (stageField L E) T Ω (stageValue L E (x i))

end Septic
