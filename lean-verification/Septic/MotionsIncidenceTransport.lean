import Septic.MotionsIncidenceField

/-! Записка 61. §6. Перенос независимых координат и уравнений между точками сечения. -/
namespace Septic.Motions
open Finset MvPolynomial IntermediateField
open scoped Classical IntermediateField
variable {k M I J : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A : I × J → M} {z w : I → M} {H : J → MvPolynomial I k} {j : J}

theorem tuple_hom {D : IntermediateField k M} {ι : Type} {x y : ι → M}
    (hi : AlgebraicIndependent k x) (hj : AlgebraicIndependent k y)
    (hd : D = adjoin k (Set.range x)) :
    ∃ f : D →ₐ[k] M, ∀ (i : ι) (u : D), u.val = x i → f u = y i := by
  subst D
  let e := hi.aevalEquivField.symm.trans hj.aevalEquivField
  refine ⟨(adjoin k (Set.range y)).val.comp e.toAlgHom,fun i u hu => ?_⟩
  let p := MvPolynomial.X (R:=k) i
  let w := algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) p
  have ha : hi.aevalEquivField w = u := Subtype.ext
    ((hi.aevalEquivField_algebraMap_apply_coe p).trans ((aeval_X _ _).trans hu.symm))
  have hb : (hj.aevalEquivField w).val = y i :=
    (hj.aevalEquivField_algebraMap_apply_coe p).trans (aeval_X _ _)
  change (e u).val = _
  rw [← ha,show e (hi.aevalEquivField w) = hj.aevalEquivField w by simp [e],hb]

noncomputable def cutCoords (k : Type) [Field k] [Algebra k M] (A : I × J → M)
    (z : I → M) (i : I) : cutPoint k A z :=
  ⟨z i,subset_adjoin _ _ (Set.mem_range_self i)⟩

noncomputable def cutMatrix (k : Type) [Field k] [Algebra k M] (A : I × J → M)
    (z : I → M) (p : I × J) : cutPoint k A z :=
  algebraMap (cutBase k A) _ ⟨A p,subset_adjoin _ _ (Set.mem_range_self p)⟩

omit [Fintype I] in
theorem Incident.map (h : Incident H A z) (f : cutPoint k A z →ₐ[k] M) :
    Incident H (f ∘ cutMatrix k A z) (f ∘ cutCoords k A z) := by
  have hh : Incident H (cutMatrix k A z) (cutCoords k A z) := by
    intro i
    let j : cutPoint k A z →ₐ[k] M := ((cutPoint k A z).restrictScalars k).val
    apply j.injective
    rw [map_sum,map_zero]
    refine Eq.trans (sum_congr rfl fun q _ => ?_) (h i)
    rw [map_mul]
    exact congrArg (fun u => A (i,q) * u) (comp_aeval_apply (cutCoords k A z) j (H q))
  intro i
  have he := congrArg f (hh i)
  simp only [map_sum,map_mul,comp_aeval_apply,map_zero] at he
  exact he

end Septic.Motions
