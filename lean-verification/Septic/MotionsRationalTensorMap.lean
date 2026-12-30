import Septic.MotionsRationalTensorLift

/-! Записка 61. §6. Кольцо многочленов над исходным тензорным квадратом вкладывается в квадрат над полем новых параметров. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {F E M K I : Type} [Field F] [Field E] [Field M] [Field K]
    [Algebra F E] [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    {t : I → M} {f : I → E} {g : E}
open MvPolynomial

theorem polynomial_tensor_injective {R : Type} [CommRing R]
    (k : MvPolynomial I (E ⊗[F] E) →+* R) (ψ : R →+* K)
    (φ : MvPolynomial I (E ⊗[F] E) →+* K) (hφ : Function.Injective φ)
    (h : ∀ a b, ψ (k (C (a ⊗ₜ[F] b))) = φ (C (a ⊗ₜ[F] b)))
    (hx : ∀ i, ψ (k (X i)) = φ (X i)) : Function.Injective k := by
  have hc : ψ.comp k = φ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply]
      induction a with
      | zero => simp
      | tmul a b => exact h a b
      | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,map_add]
    exact hx
  intro a b he
  apply hφ
  rw [← hc,RingHom.comp_apply,RingHom.comp_apply,he]

set_option maxHeartbeats 650000 in
theorem tuple_tensor_map [IsDomain (E ⊗[F] E)]
    (ht : AlgebraicIndependent E t) (hm : adjoin E (Set.range t) = ⊤) :
    let D := adjoin F (Set.range t)
    ∃ k : MvPolynomial I (E ⊗[F] E) →+* M ⊗[D] M, Function.Injective k ∧
      (∀ a b, k (C (a ⊗ₜ[F] b)) = (algebraMap E M a ⊗ₜ[D] algebraMap E M b)) ∧
      ∀ i, k (X i) = (t i ⊗ₜ[D] (1:M)) := by
  intro D
  let l : M →ₐ[D] M ⊗[D] M := Algebra.TensorProduct.includeLeft
  let r : M →ₐ[D] M ⊗[D] M := Algebra.TensorProduct.includeRight
  have ha (a : F) : l (algebraMap E M (algebraMap F E a)) =
      r (algebraMap E M (algebraMap F E a)) := by
    rw [← IsScalarTower.algebraMap_apply]
    exact scalar_tensors D M (⟨_,D.algebraMap_mem a⟩ : D)
  obtain ⟨j,hj⟩ := tensor_pair_ring (F := F) (l.toRingHom.comp (algebraMap E M))
    (r.toRingHom.comp (algebraMap E M)) ha
  have he (a b) : j (a ⊗ₜ[F] b) = (algebraMap E M a ⊗ₜ[D] algebraMap E M b) := by
    rw [hj]
    change (algebraMap E M a ⊗ₜ[D] (1 : M))*((1 : M) ⊗ₜ[D] algebraMap E M b) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  let k := eval₂Hom j (fun i => l (t i))
  have hk (a : E ⊗[F] E) : k (C a) = j a := by simp [k]
  have hk' (i : I) : k (X i) = (t i ⊗ₜ[D] (1:M)) := by
    change k (X i) = l (t i)
    simp [k]
  refine ⟨k,?_,fun a b => (hk _).trans (he a b),hk'⟩
  let R := MvPolynomial I (E ⊗[F] E)
  let φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  obtain ⟨ψ,hψ,hψ'⟩ := tuple_tensor_lifts ht hm φ hφ
  exact polynomial_tensor_injective k ψ φ hφ
    (fun a b => by rw [hk,he,hψ]) (fun i => by rw [hk',hψ'])

end Septic.Motions
