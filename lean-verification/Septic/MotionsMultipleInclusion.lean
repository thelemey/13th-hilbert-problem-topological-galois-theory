import Septic.MotionsMultipleParameters

/-! Записка 61. §6. Целостность исходного произведения сохраняется при включении в тензорный квадрат над полем нескольких сечений. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {F E M K I : Type} [Field F] [Field E] [Field M] [Field K] [Finite I]
    [Algebra F E] [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    {t : I → M} {f : I → E} {g : E}

theorem multiple_inclusion [IsDomain (E ⊗[F] E)]
    (hi : AlgebraicIndependent F (joinCoordinates f g))
    (ht : AlgebraicIndependent E t) (hm : adjoin E (Set.range t) = ⊤) :
    let D := parameterField F t f g
    ∃ j : E ⊗[F] E →+* M ⊗[D] M, Function.Injective j ∧
      ∀ a b, j (a ⊗ₜ[F] b) = (algebraMap E M a ⊗ₜ[D] algebraMap E M b) := by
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
  refine ⟨j,?_,he⟩
  obtain ⟨K,hK,φ,u,v,hφ,h₁,h₂,h₃⟩ := multiple_secants hi ht hm
  have hu (a : F) : u (algebraMap F M a) = v (algebraMap F M a) := by
    have hh := congrArg φ (scalar_tensors F E a)
    simpa only [h₃,map_one,mul_one,one_mul,← IsScalarTower.algebraMap_apply] using hh
  have hv (a : D) : u (algebraMap D M a) = v (algebraMap D M a) := by
    apply tensor_eq_on_adjoin u v hu (s := Set.range (cutParameters t f g)) _ a
    rintro _ ⟨(i|i),rfl⟩
    · exact h₁ i
    · exact h₂ i
  obtain ⟨ψ,hψ⟩ := tensor_pair_ring u v hv
  apply pure_tensor_injective j ψ φ hφ
  intro a b
  rw [he,hψ,h₃]

end Septic.Motions
