import Septic.TorusRealize

/-! Записка 60. §4. Поле симметрических коэффициентов матрицы и реализация всех перестановок элементов. -/
namespace Septic.Cost
open IntermediateField Torus
open scoped Classical IntermediateField
variable {k M I : Type} [Field k] [Field M] [Algebra k M] {x : I → M} {c : I → k} {a : I}
variable [Fintype I]

noncomputable def matrixBase (k : Type) [Field k] [Algebra k M] (x : I → M) :=
  (trivialWeight _).base k (x ∘ (Fintype.equivFin I).symm)

theorem matrixBase_le (k : Type) [Field k] [Algebra k M] (x : I → M) :
    matrixBase k x ≤ adjoin k (Set.range x) := by
  apply le_trans ((trivialWeight _).base_le k (x ∘ (Fintype.equivFin I).symm))
  exact adjoin.mono _ _ _ (Set.range_comp_subset_range _ _)

theorem matrixBase_algebraic (k : Type) [Field k] [Algebra k M] (x : I → M) (i : I) :
    IsAlgebraic (matrixBase k x) (x i) := by
  unfold matrixBase
  rw [trivial_base]
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using
    unordered_algebraic k (x ∘ (Fintype.equivFin I).symm) (Fintype.equivFin I i)

theorem matrixBase_map {N : Type} [Field N] [Algebra k N] (f : M →ₐ[k] N) (x : I → M) :
    (matrixBase k x).map f = matrixBase k (f ∘ x) :=
  (trivialWeight _).base_map f _

theorem matrixBase_permute [IsGalois (matrixBase k x) M] (hi : AlgebraicIndependent k x)
    (p : Equiv.Perm I) : ∃ g : M ≃ₐ[matrixBase k x] M, ∀ i, g (x i) = x (p i) := by
  let e := Fintype.equivFin I
  let q := e.symm.trans (p.trans e)
  letI : IsGalois ((trivialWeight _).base k (x ∘ e.symm)) M := inferInstanceAs (IsGalois (matrixBase k x) M)
  obtain ⟨g,hg⟩ := (trivialWeight _).realize (hi.comp e.symm e.symm.injective) q rfl
  refine ⟨g,fun i => ?_⟩
  simpa only [Function.comp_apply,q,Equiv.trans_apply,Equiv.symm_apply_apply]
    using hg (e i)

end Septic.Cost
