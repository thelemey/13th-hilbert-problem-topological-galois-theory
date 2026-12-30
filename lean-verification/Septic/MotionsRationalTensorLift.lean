import Septic.MotionsLiftSlopes

/-! Записка 61. §6. Два вложения поля со свободными параметрами, совпадающие на параметрах. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {F E M K I : Type} [Field F] [Field E] [Field M] [Field K]
    [Algebra F E] [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    {t : I → M} {f : I → E} {g : E}
open MvPolynomial

theorem tuple_ring_lift {R : Type} [CommRing R] [IsDomain R]
    (ht : AlgebraicIndependent E t) (hm : adjoin E (Set.range t) = ⊤)
    (j : E →+* R) (φ : MvPolynomial I R →+* K) (hφ : Function.Injective φ) :
    ∃ u : M →+* K, (∀ i, u (t i) = φ (X i)) ∧ ∀ a, u (algebraMap E M a) = φ (C (j a)) := by
  letI : Algebra R K := (φ.comp C).toAlgebra
  letI : Algebra E R := j.toAlgebra
  letI : Algebra E K := ((φ.comp C).comp j).toAlgebra
  letI : IsScalarTower E R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a : MvPolynomial I R →ₐ[R] K := { φ with commutes' := fun _ => rfl }
  have hx : AlgebraicIndependent R (fun i => φ (X i)) :=
    (MvPolynomial.algebraicIndependent_X I R).map' (f:=a) hφ
  obtain ⟨u,hu⟩ := rational_tuple ht hm (hx.restrictScalars j.injective)
  exact ⟨u.toRingHom,hu,fun x => u.commutes x⟩

theorem tuple_tensor_lifts [IsDomain (E ⊗[F] E)]
    (ht : AlgebraicIndependent E t) (hm : adjoin E (Set.range t) = ⊤)
    (φ : MvPolynomial I (E ⊗[F] E) →+* K) (hφ : Function.Injective φ) :
    let D := adjoin F (Set.range t)
    ∃ ψ : M ⊗[D] M →+* K,
      (∀ a b, ψ (algebraMap E M a ⊗ₜ[D] algebraMap E M b) = φ (C (a ⊗ₜ[F] b))) ∧
        ∀ i, ψ (t i ⊗ₜ[D] (1:M)) = φ (X i) := by
  intro D
  let l : E →ₐ[F] E ⊗[F] E := Algebra.TensorProduct.includeLeft
  let r : E →ₐ[F] E ⊗[F] E := Algebra.TensorProduct.includeRight
  obtain ⟨u,hu,hu'⟩ := tuple_ring_lift ht hm l.toRingHom φ hφ
  obtain ⟨v,hv,hv'⟩ := tuple_ring_lift ht hm r.toRingHom φ hφ
  have he (a : F) : u (algebraMap F M a) = v (algebraMap F M a) := by
    rw [IsScalarTower.algebraMap_apply F E M,hu',hv']
    exact congrArg (fun z => φ (C z)) (scalar_tensors F E a)
  have he' (a : D) : u (algebraMap D M a) = v (algebraMap D M a) := by
    apply tensor_eq_on_adjoin u v he (s:=Set.range t) _ a
    rintro _ ⟨i,rfl⟩
    rw [hu,hv]
  obtain ⟨ψ,hψ⟩ := tensor_pair_ring u v he'
  refine ⟨ψ,fun a b => ?_,fun i => by rw [hψ,hu,map_one,mul_one]⟩
  rw [hψ,hu',hv',← map_mul,← map_mul]
  change φ (C ((a ⊗ₜ[F] (1:E))*((1:E) ⊗ₜ[F] b))) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

end Septic.Motions
