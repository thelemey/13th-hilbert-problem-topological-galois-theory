import Septic.RegularTensor
import Septic.IntegralProduct

/-! Записка 58. §8. Инъективность на произведении с кривой по одной трансцендентной координате. -/
namespace Septic.Price
open IntermediateField Polynomial
open scoped Classical IntermediateField IntermediateField.algebraAdjoinAdjoin TensorProduct
variable {k U B Ω : Type} [Field k] [Field U] [Field B] [Field Ω] [Algebra k U]
    [Algebra k B] [Algebra k Ω] [Algebra B Ω] [IsScalarTower k B Ω] {a : U}

theorem algebraic_image {R : Type} [CommRing R] [Nontrivial R]
    [Algebra k R] [Algebra B R] [IsScalarTower k B R]
    (r : U →ₐ[k] R) (hu : Algebra.IsAlgebraic k⟮a⟯ U) (x : U) :
    IsAlgebraic (Algebra.adjoin B {r a}) (r x) := by
  let S := Algebra.adjoin B {r a}
  have hm : Algebra.adjoin k {a} ≤ (S.restrictScalars k).comap r := by
    refine Algebra.adjoin_le ?_
    exact Set.singleton_subset_iff.mpr (show r a ∈ S from Algebra.subset_adjoin rfl)
  let f : Algebra.adjoin k {a} →+* S :=
    (r.comp (Algebra.adjoin k {a}).val).toRingHom.codRestrict S.toSubring
      (fun z => hm z.property)
  have hi : Function.Injective f :=
    fun _ _ he => Subtype.ext (r.injective (congrArg Subtype.val he))
  have ha : IsAlgebraic (Algebra.adjoin k {a}) x :=
    (Algebra.IsAlgebraic.isAlgebraic (R:=k⟮a⟯) x).restrictScalars _
  exact IsAlgebraic.ringHom_of_comp_eq f r ha hi rfl

theorem curve_tensor [IsAlgClosed k] (j : U →ₐ[k] Ω)
    (hu : Algebra.IsAlgebraic k⟮a⟯ U) (ht : Transcendental B (j a)) :
    Function.Injective (tensorEval B j) := by
  let T := B ⊗[k] U
  letI : IsDomain (B ⊗[k] U) := integral_product k B U
  let r : U →ₐ[k] T := Algebra.TensorProduct.includeRight
  let S := Algebra.adjoin B {r a}
  have ha (z : B ⊗[k] U) : IsAlgebraic S z := by
    induction z with
    | zero => exact isAlgebraic_zero
    | add z w hz hw => exact hz.add hw
    | tmul b x =>
      let c : S := ⟨_,S.algebraMap_mem b⟩
      have he : algebraMap S T c * r x = b ⊗ₜ[k] x := by
        change (b ⊗ₜ[k] (1:U)) * ((1:B) ⊗ₜ[k] x) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
      rw [← he]
      exact (isAlgebraic_algebraMap (A:=T) (R:=S) c).mul (algebraic_image r hu x)
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  by_contra hn
  obtain ⟨s,hs,d,hd⟩ := (ha z).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hn)
  have he : tensorEval B j s.val = 0 := by
    change tensorEval B j (algebraMap S T s) = 0
    rw [hd,map_mul,hz,zero_mul]
  obtain ⟨p,hp⟩ := Algebra.adjoin_eq_exists_aeval B (r a) s
  have hj : tensorEval B j (r a) = j a := by
    change tensorEval B j (1 ⊗ₜ[k] a) = _
    rw [tensorEval_tmul,map_one,one_mul]
  have hh : aeval (j a) p = 0 := by
    rw [← hj,aeval_algHom,AlgHom.comp_apply,hp,he]
  have h₀ := transcendental_iff.mp ht p hh
  exact hs (Subtype.ext (hp.symm.trans (by rw [h₀,map_zero];rfl)))

end Septic.Price
