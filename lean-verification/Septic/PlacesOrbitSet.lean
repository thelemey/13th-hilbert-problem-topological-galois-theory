import Septic.PlacesRationalAction
import Septic.NinetyConstantModel

/-! Записка 59. §5. Устойчивая конечная система образующих с тремя заданными функциями. -/
namespace Septic.Places
open IntermediateField
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower k K Ω]

omit [Algebra k K] [IsScalarTower k K Ω] in
theorem orbit_set [Finite (Ω ≃ₐ[K] Ω)] (hg : (⊤ : IntermediateField k Ω).FG)
    (y : Fin 3 → K) :
    ∃ S : Set Ω, S.Finite ∧ (∀ i, algebraMap K Ω (y i) ∈ S) ∧ adjoin k S = ⊤ ∧
      ∀ σ : Ω ≃ₐ[K] Ω, ∀ x ∈ S, σ x ∈ S := by
  obtain ⟨s,hs,he⟩ := fg_def.mp hg
  let T := s ∪ Set.range (algebraMap K Ω ∘ y)
  let S := ⋃ σ : Ω ≃ₐ[K] Ω, σ '' T
  have hh : T ⊆ S := fun x hx => Set.mem_iUnion.mpr ⟨1,x,hx,rfl⟩
  refine ⟨S,Set.finite_iUnion (fun σ => (hs.union (Set.finite_range _)).image σ),
    fun i => hh (Or.inr (Set.mem_range_self i)),?_,?_⟩
  · exact top_le_iff.mp (he ▸ adjoin.mono k s S (Set.subset_union_left.trans hh))
  intro σ x hx
  obtain ⟨τ,a,ha,rfl⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨σ*τ,a,ha,rfl⟩

theorem over_constants (σ : Ω ≃ₐ[K] Ω) (c : k) :
    σ (algebraMap k Ω c) = algebraMap k Ω c :=
  (σ.restrictScalars k).commutes c

theorem model_stable {F : Type} [Field F] [Algebra F k] [Algebra F Ω] [IsScalarTower F k Ω]
    {S : Set Ω} {σ : Ω ≃ₐ[K] Ω} (hs : ∀ x ∈ S, σ x ∈ S) :
    StableCoefficients (adjoin F S) σ.toRingEquiv := by
  let B := adjoin F S
  let e := (σ.restrictScalars k).restrictScalars F
  have he : B ≤ B.comap e.toAlgHom :=
    adjoin_le_iff.mpr (fun x hx => subset_adjoin F S (hs x hx))
  exact fun a => ⟨⟨_,he a.property⟩,rfl⟩

end Septic.Places
