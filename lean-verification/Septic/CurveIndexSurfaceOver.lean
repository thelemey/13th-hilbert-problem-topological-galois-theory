import Septic.CurveIndexSurfaceColumn
import Septic.MotionsRestrictEmbedding

/-! Записка 04. §7. Порождение поля сечения и действие вложений на матрице гиперплоскостей. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k M I J U : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A B : I × J → M} {z w : U → M} {H : J → MvPolynomial U k} {j : J}

noncomputable abbrev fullPoint (k : Type) [Field k] [Algebra k M] (A : I × J → M) (z : U → M) :=
  adjoin (cutBase k A) (Set.range z)

noncomputable def fullMatrix (k : Type) [Field k] [Algebra k M] (A : I × J → M)
    (z : U → M) (p : I × J) : fullPoint k A z :=
  algebraMap (cutBase k A) _ ⟨A p,subset_adjoin _ _ (Set.mem_range_self p)⟩

omit [Fintype I] [Fintype J] in
theorem full_generation (k : Type) [Field k] [Algebra k M] (A : I × J → M) (z : U → M) :
    adjoin k (Set.range (fullMatrix k A z) ∪
      Set.range (innerPoint (cutBase k A) z)) = ⊤ := by
  let N := fullPoint k A z
  let e : N →ₐ[k] M := (N.restrictScalars k).val
  apply IntermediateField.map_injective e
  rw [adjoin_map,Set.image_union,← Set.range_comp,← Set.range_comp]
  rw [show e ∘ fullMatrix k A z = A from rfl,show e ∘ innerPoint (cutBase k A) z = z from rfl]
  have he : N.restrictScalars k = adjoin k (Set.range A ∪ Set.range z) := by
    rw [show N = fullPoint k A z from rfl,fullPoint,cutBase,adjoin_adjoin_left]
  rw [← he]
  ext w
  exact ⟨fun hw => ⟨⟨w,hw⟩,trivial,rfl⟩,by rintro ⟨b,_,rfl⟩;exact b.property⟩

omit [Fintype I] in
theorem Meets.internal (h : Meets H A z) :
    Meets H (fullMatrix k A z) (innerPoint (cutBase k A) z) := by
  intro i
  let e : fullPoint k A z →ₐ[k] M := ((fullPoint k A z).restrictScalars k).val
  apply e.injective
  rw [map_sum,map_zero]
  refine Eq.trans (sum_congr rfl fun q _ => ?_) (h i)
  rw [map_mul]
  exact congrArg (fun u => A (i,q) * u) (comp_aeval_apply (innerPoint (cutBase k A) z) e (H q))

omit [Fintype I] in
theorem Meets.map {N : Type} [Field N] [Algebra k N] (h : Meets H A z) (f : M →ₐ[k] N) :
    Meets H (f ∘ A) (f ∘ z) := by
  intro i
  have hh := congrArg f (h i)
  simpa only [map_sum,map_mul,map_zero,comp_aeval_apply,Function.comp_apply] using hh

end Septic.CurveIndex
