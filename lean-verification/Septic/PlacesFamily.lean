import Septic.NormalAll
import Septic.SmallField

/-! Записка 59. §§1–2. Одно поколение аргументов и нормальность композитов. -/
namespace Septic.Places
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω]

abbrev Argument (k K : Type) [Field k] [Field K] [Algebra k K] :=
  {D : IntermediateField k K // Algebra.trdeg k D < 3}

def elements (Ω : Type) [Field Ω] [Algebra K Ω] (D : Argument k K) : Set Ω :=
  {z | IsAlgebraic D.val z}

noncomputable def piece (Ω : Type) [Field Ω] [Algebra K Ω] (D : Argument k K) :
    IntermediateField K Ω := adjoin K (elements Ω D)

noncomputable def pile (Ω : Type) [Field Ω] [Algebra K Ω] (s : Finset (Argument k K)) :
    IntermediateField K Ω := ⨆ D ∈ s, piece Ω D

noncomputable def generation (k K Ω : Type) [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] : IntermediateField K Ω :=
  ⨆ D : Argument k K, piece Ω D

theorem generation_eq : generation k K Ω = adjoin K (⋃ D : Argument k K, elements Ω D) :=
  (adjoin_iUnion K (elements Ω (k:=k) (K:=K))).symm

theorem piece_stable (D : Argument k K) (σ : Ω ≃ₐ[K] Ω) {z : Ω}
    (hz : z ∈ piece Ω D) : σ z ∈ piece Ω D := by
  unfold piece at *
  induction hz using adjoin_induction with
  | mem z hz =>
    exact subset_adjoin K _ (show IsAlgebraic D.val (σ z) from
      (show IsAlgebraic D.val z from hz).algHom (σ.restrictScalars D.val).toAlgHom)
  | algebraMap a => rw [σ.commutes];exact IntermediateField.algebraMap_mem _ _
  | add z w _ _ hz hw => rw [map_add];exact add_mem hz hw
  | inv z _ hz => rw [map_inv₀];exact inv_mem hz
  | mul z w _ _ hz hw => rw [map_mul];exact mul_mem hz hw

variable [IsGalois K Ω]

instance piece_galois (D : Argument k K) : IsGalois K (piece Ω D) := by
  apply (InfiniteGalois.normal_iff_isGalois _).mp
  constructor
  intro σ hs τ
  apply (mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  change τ (σ (τ.symm x)) = x
  rw [(mem_fixingSubgroup_iff _ _).mp hs _ (piece_stable D τ.symm hx),τ.apply_symm_apply]

instance pile_normal (s : Finset (Argument k K)) : Normal K (pile Ω s) := by
  have he : pile Ω s = ⨆ D : ↥s, piece Ω D.val := by simp [pile,iSup_subtype]
  rw [he]
  infer_instance

instance generation_normal : Normal K (generation k K Ω) := by
  unfold generation
  infer_instance

end Septic.Places
