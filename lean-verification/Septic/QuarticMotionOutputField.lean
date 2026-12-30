import Septic.QuarticMotionOutputParameter
import Septic.QuarticMotionMarkedField

/-! Записка 62. §8. Поле координат с коэффициентами в поле выхода есть L(u,v,w). -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}

open IntermediateField
variable {a b z u v : M}

noncomputable abbrev outputField (k : Type) [Field k] [Algebra k M] (x : Label → M) (u v w : M) :=
  adjoin k (Set.range (normed (values x (quartic u v w)) 0 1))

theorem output_inside (k : Type) [Field k] [Algebra k M] (x : Label → M) (u v w : M) :
    outputField k x u v w ≤ adjoin k (coordinateSet x ![u,v,w]) := by
  refine (normed_le k _ _ _).trans (adjoin_le_iff.mpr ?_)
  rintro _ ⟨i,rfl⟩
  let L := adjoin k (coordinateSet x ![u,v,w])
  have hi : x i ∈ L := subset_adjoin k _ (Or.inl (Set.mem_range_self i))
  have hm (j : Fin 3) : ![u,v,w] j ∈ L := subset_adjoin k _ (Or.inr (Set.mem_range_self j))
  rw [values,quartic_eval]
  exact add_mem (add_mem (add_mem (pow_mem hi _) (mul_mem (hm 0) (pow_mem hi _)))
    (mul_mem (hm 1) (pow_mem hi _))) (mul_mem (hm 2) hi)

theorem output_field (k : Type) [Field k] [Algebra k M] (u v w : M) (hx : RootLabels a b z x) :
    (adjoin (outputField k x u v w) (coordinateSet x ![u,v,w])).restrictScalars k =
      (septicField k a b z x).restrictScalars k ⊔ adjoin k (Set.range ![u,v,w]) := by
  rw [restrictScalars_adjoin_eq_sup,sup_eq_right.mpr (output_inside k x u v w),
    marked_field k hx,coordinateSet,adjoin_union]

end Septic.QuarticMotion
