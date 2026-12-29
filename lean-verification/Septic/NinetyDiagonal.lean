import Septic.NinetyInvariantSeries

/-! Записка 52. Усреднённые сечения принадлежат композиту и инвариантны относительно диагонального действия. -/
namespace Septic.Ninety
open Finset IntermediateField Module
open scoped Classical IntermediateField
variable {k M K N P G : Type} [Field k] [Field M] [Field K] [Field N] [Field P]
    [Algebra k M] [Algebra k P] [Algebra P K] [Algebra K N] [Algebra k N]
    [Algebra P N] [IsScalarTower P K N] [IsScalarTower k P N]
    {l : k} {s : M} {B : Layers l s} {j : M →ₐ[k] N}
    [Group G] [Fintype G] {τ : G →* (P ≃ₐ[k] P)} {ρ : G →* (M ≃ₐ[k⟮s⟯] M)}
    {x : N}

theorem averaged_mem (hx : x ∈ averagedSpace (K:=K) τ ρ B j) :
    x ∈ adjoin P (Set.range j) := by
  let T := adjoin P (Set.range j)
  change x ∈ (T.restrictScalars k).toSubalgebra.toSubmodule
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨t,y,_,rfl⟩
  apply Submodule.sum_mem
  intro g _
  rw [Algebra.smul_def,← IsScalarTower.algebraMap_apply P K N]
  exact T.mul_mem (T.algebraMap_mem _) (subset_adjoin P _ (Set.mem_range_self _))

variable {Ω : Type} [Field Ω] [Algebra k Ω]

omit [IsScalarTower k P N] in
theorem averaged_diagonal (hx : x ∈ averagedSpace (K:=K) τ ρ B j) (g : G)
    (f h : N →ₐ[k] Ω)
    (hf : ∀ t, f (algebraMap P N t) = h (algebraMap P N (τ g t)))
    (hh : ∀ y, f (j y) = h (j (ρ g y))) : f x = h x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨t,y,_,rfl⟩
    unfold translated
    simp only [map_sum,Algebra.smul_def,← IsScalarTower.algebraMap_apply P K N,
      map_mul,hf,hh]
    simpa only [Equiv.coe_mulLeft,map_mul,AlgEquiv.mul_apply] using
      Equiv.sum_comp (Equiv.mulLeft g)
        (fun p : G => h (algebraMap P N (τ p t)) * h (j (ρ p y)))
  · rw [map_zero,map_zero]
  · intro a b _ _ ha hb
    rw [map_add,map_add,ha,hb]
  intro c a _ ha
  rw [map_smul,map_smul,ha]

end Septic.Ninety
