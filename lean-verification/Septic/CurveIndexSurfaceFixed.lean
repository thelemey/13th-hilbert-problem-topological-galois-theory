import Septic.CurveIndexSurfaceOver

/-! Записка 04. §7. Восстановление исключённого столбца при переносе точек одного сечения. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k M I J U : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A B : I × J → M} {z w : U → M} {H : J → MvPolynomial U k} {j : J}

omit [Fintype I] in
theorem Meets.fixed {D : IntermediateField k M}
    (h : Meets H A z) (hj : aeval z (H j) ≠ 0)
    (hw : Meets H A w) (hj' : aeval w (H j) ≠ 0)
    (hd : ∀ p, offColumn A j p ∈ D)
    (f : adjoin D (Set.range z) →ₐ[D] M)
    (hf : ∀ i (a : adjoin D (Set.range z)), a.val = z i → f a = w i) :
    ∃ r : fullPoint k A z →ₐ[cutBase k A] M, r ∘ innerPoint (cutBase k A) z = w := by
  let T := adjoin D (Set.range z)
  have he (p) : A p ∈ T := h.in_field (D:=T.restrictScalars k) hj
    (fun p => T.algebraMap_mem (⟨_,hd p⟩ : D))
    (fun i => subset_adjoin D _ (Set.mem_range_self i)) p
  let b (p) : T := ⟨A p,he p⟩
  let y := innerPoint D z
  have hy : f ∘ y = w := funext fun i => hf i _ rfl
  have hu : Meets H b y := by
    intro i
    let e : T →ₐ[k] M := (T.restrictScalars k).val
    apply e.injective
    rw [map_sum,map_zero]
    refine Eq.trans (sum_congr rfl fun q _ => ?_) (h i)
    rw [map_mul]
    exact congrArg (fun u => A (i,q) * u) (comp_aeval_apply y e (H q))
  have hv : Meets H (f ∘ b) (f ∘ y) := hu.map (f.restrictScalars k)
  rw [hy] at hv
  have hb : f ∘ b = A := hw.same hj' hv fun i q hq =>
    f.commutes (⟨A (i,q),hd (i,⟨q,hq⟩)⟩ : D)
  have hl : cutBase k A ≤ T.restrictScalars k :=
    adjoin_le_iff.mpr (by rintro _ ⟨p,rfl⟩;exact he p)
  have ha : (f.restrictScalars k).comp (inclusion hl) = (cutBase k A).val := by
    apply adjoin_algHom_ext
    rintro _ ⟨p,rfl⟩
    exact congrFun hb p
  have ht : (fullPoint k A z).restrictScalars k ≤ T.restrictScalars k := by
    rw [fullPoint,restrictScalars_adjoin_eq_sup]
    exact sup_le hl (adjoin_le_iff.mpr (by rintro _ ⟨i,rfl⟩; exact (y i).property))
  let r := (f.restrictScalars k).comp (inclusion ht)
  exact ⟨⟨r.toRingHom,fun a => DFunLike.congr_fun ha a⟩,hy⟩

end Septic.CurveIndex
