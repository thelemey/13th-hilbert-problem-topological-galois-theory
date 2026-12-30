import Septic.NinetySmallAction

/-! Записка 52. §8. Конечное множество, содержащее сразу все сопряжённые малых образующих. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k P Ω : Type} [Field k] [Field P] [Field Ω] [Algebra k P] [Algebra k Ω]
    [Algebra P Ω] [IsScalarTower k P Ω] {K : IntermediateField k Ω}

theorem finite_conjugates [Algebra.IsAlgebraic K Ω] (a : Ω) :
    (Set.range fun σ : Ω ≃ₐ[K] Ω => σ a).Finite := by
  let A := K⟮a⟯
  letI : FiniteDimensional K A := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic (R:=K) a).isIntegral
  let x : A := ⟨a,mem_adjoin_simple_self K a⟩
  apply (Set.finite_range (fun j : A →ₐ[K] Ω => j x)).subset
  rintro _ ⟨σ,rfl⟩
  exact ⟨σ.toAlgHom.comp A.val,rfl⟩

omit [Algebra k P] [IsScalarTower k P Ω] in
theorem finite_orbit_model [Algebra.IsAlgebraic K Ω] {S : Set P} (hs : S.Finite) :
    ∃ V : Set Ω, V.Finite ∧ ∀ (σ : Ω ≃ₐ[K] Ω) (a : P), a ∈ S →
      σ (algebraMap P Ω a) ∈ V := by
  refine ⟨⋃ a ∈ S, Set.range fun σ : Ω ≃ₐ[K] Ω => σ (algebraMap P Ω a),
    hs.biUnion (fun a _ => finite_conjugates _),fun σ a ha => ?_⟩
  exact Set.mem_biUnion ha ⟨σ,rfl⟩

variable {F : Type} [Field F] [Algebra F k] [Algebra F P] [Algebra F Ω]
    [IsScalarTower F k P] [IsScalarTower F k Ω] {S : Set P} {V : Set Ω}

theorem orbit_in_model (σ : Ω ≃ₐ[K] Ω)
    (h : ∀ a ∈ S, σ (algebraMap P Ω a) ∈ V) (a : adjoin F S) :
    σ (algebraMap P Ω a.val) ∈ adjoin F V := by
  let i : P →ₐ[F] Ω := (IsScalarTower.toAlgHom k P Ω).restrictScalars F
  let j := ((σ.restrictScalars k).restrictScalars F).toAlgHom.comp i
  have hh : adjoin F S ≤ (adjoin F V).comap j :=
    adjoin_le_iff.mpr (fun x hx => subset_adjoin F V (h x hx))
  exact hh a.property

omit [Algebra F k] [IsScalarTower F k P] [IsScalarTower F k Ω] in
theorem independent_in_submodel {B : IntermediateField F P} {C : IntermediateField F Ω}
    {u : Fin 2 → k} (h : AlgebraicIndependent C (algebraMap k Ω ∘ u))
    (hi : ∀ a : B, algebraMap P Ω a.val ∈ C) :
    AlgebraicIndependent B (algebraMap k P ∘ u) := by
  let i : B →+* C := ((algebraMap P Ω).comp (algebraMap B P)).codRestrict C hi
  have he : algebraMap k Ω ∘ u = algebraMap P Ω ∘ (algebraMap k P ∘ u) :=
    funext fun a => IsScalarTower.algebraMap_apply k P Ω (u a)
  rw [he] at h
  exact AlgebraicIndependent.of_ringHom_of_comp_eq i (algebraMap P Ω) h i.injective rfl

end Septic.Ninety
