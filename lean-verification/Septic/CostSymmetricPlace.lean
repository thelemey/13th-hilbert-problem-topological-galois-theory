import Septic.CostDirectionAction
import Septic.CostMatrixBase
import Septic.CostAbsoluteLift

/-! Записка 60. §4. Подъём всех симметрий специального слоя в группу разложения одного места. -/
namespace Septic.Cost
open IntermediateField Torus
open scoped Classical IntermediateField
variable {k M I : Type} [Field k] [Field M] [Algebra k M] {x : I → M} {c : I → k} {a : I}
variable [Fintype I]

theorem symmetric_place [Infinite k] [IsGalois (matrixBase k x) M]
    (hi : AlgebraicIndependent k x) (c : I → k) (a : I) :
    ∃ (V : ValuationSubring M) (j : k →+* Resid V),
      (∀ b, Reduces V (algebraMap k M b) (j b)) ∧ (∀ i, Reduces V (x i) (j (c i))) ∧
      ∀ p : Equiv.Perm I, (∀ i, c (p i) = c i) → p a = a →
        ∃ σ : M ≃ₐ[k] M, (∀ i, σ (x i) = x (p i)) ∧ ∀ u, Reduces V u 0 → Reduces V (σ u) 0 := by
  obtain ⟨V,l,hb,ht⟩ := direction_place hi c a
  obtain ⟨j,hj,hx⟩ := direction_reduce hi hb ht
  letI : Algebra k (Resid V) := j.toAlgebra
  refine ⟨V,j,hj,hx,fun p hp ha => ?_⟩
  let L := extendScalars (matrixBase_le k x)
  obtain ⟨g,hg⟩ := matrixBase_permute hi p
  have he (u) (hu : u ∈ L) (h : Reduces V u 0) : Reduces V (g u) 0 :=
    direction_preserves (σ:=g.restrictScalars k) hi hb ht hg hp ha u hu h
  obtain ⟨s,hs,hs'⟩ := absolute_lift hj L g he
  refine ⟨s.restrictScalars k,fun i => ?_,hs'⟩
  exact (hs (x i) (subset_adjoin k _ (Set.mem_range_self i))).trans (hg i)

theorem mapped_residue {V : ValuationSubring M} {j : k →+* Resid V}
    (hj : ∀ b, Reduces V (algebraMap k M b) (j b))
    {σ : M ≃ₐ[k] M} (hs : ∀ u, Reduces V u 0 → Reduces V (σ u) 0)
    {u : M} {b : k} (h : Reduces V u (j b)) : Reduces V (σ u) (j b) := by
  have hh := h.sub (hj b)
  rw [sub_self] at hh
  have ht := hs _ hh
  rw [map_sub,σ.commutes] at ht
  have he := ht.add (hj b)
  rwa [sub_add_cancel,zero_add] at he

end Septic.Cost
