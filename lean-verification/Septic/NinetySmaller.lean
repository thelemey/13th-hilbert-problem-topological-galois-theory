import Septic.NinetyProduct

/-! Записка 52. Выделение подкомпозита над полем определения коэффициентов. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical TensorProduct IntermediateField
variable {k M P K N : Type} [Field k] [Field M] [Field P] [Field K] [Field N]
    [Algebra k M] [Algebra k P] [Algebra P K] [Algebra k K] [IsScalarTower k P K]
    [Algebra k N] [Algebra K N] [Algebra P N]
    [IsScalarTower k K N] [IsScalarTower k P N] [IsScalarTower P K N]
    {j : M →ₐ[k] N}

omit [IsScalarTower k K N] [IsScalarTower P K N] [IsScalarTower k P K] in
theorem smaller_inputs (P : Type) [Field P] [Algebra k P] [Algebra P N]
    [IsScalarTower k P N] (j : M →ₐ[k] N) :
    ∃ (T : IntermediateField P N) (i : M →ₐ[k] T),
      adjoin P (Set.range i) = ⊤ ∧ ∀ x, T.val (i x) = j x := by
  let T := adjoin P (Set.range j)
  let i : M →ₐ[k] T := j.codRestrict (T.restrictScalars k).toSubalgebra
    (fun x => subset_adjoin P _ (Set.mem_range_self x))
  refine ⟨T,i,?_,fun _ => rfl⟩
  let D := adjoin P (Set.range i)
  have he : D.map T.val = T := by
    rw [show D = adjoin P (Set.range i) from rfl,adjoin_map,← Set.range_comp]
    rfl
  apply top_le_iff.mp
  intro u _
  have hu : u.val ∈ D.map T.val := he.symm ▸ u.property
  obtain ⟨x,hx,hx'⟩ := hu
  exact T.val.injective hx' ▸ hx

omit [IsScalarTower k P N] in
theorem smaller_injective {T : Type} [Field T] [Algebra k T] [Algebra P T] [IsScalarTower k P T]
    (i : M →ₐ[k] T) (f : T →ₐ[P] N) (he : ∀ x, f (i x) = j x)
    (hi : Function.Injective (tensorEval K j)) : Function.Injective (tensorEval P i) := by
  let g := IsScalarTower.toAlgHom k P K
  let φ := Algebra.TensorProduct.map g (AlgHom.id k M)
  have hh (t) : tensorEval K j (φ t) = f (tensorEval P i t) := by
    induction t with
    | zero => simp
    | tmul a b =>
      change algebraMap K N (algebraMap P K a) * j b = f (algebraMap P T a * i b)
      rw [map_mul,f.commutes,he,← IsScalarTower.algebraMap_apply P K N]
    | add _ _ h₁ h₂ => rw [map_add,map_add,map_add,map_add,h₁,h₂]
  intro a b hab
  exact tensor_left_injective g g.injective
    (hi ((hh a).trans ((congrArg f hab).trans (hh b).symm)))

end Septic.Ninety
