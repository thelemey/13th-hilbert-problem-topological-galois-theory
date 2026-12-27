import Septic.TensorPair
import Septic.GenericSecants

/-! Записка 44, §9. В тензорном квадрате над полем общего сечения
две копии исходного поля по-прежнему линейно разделены над константами.
Левую обратную карту после вложения в поле даёт секущая. -/
namespace Septic
open IntermediateField
open scoped IntermediateField TensorProduct
variable {F E M : Type} [Field F] [Field E] [Field M]
    [Algebra F E] [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    {t : M} {f g : E}

noncomputable abbrev sectionField (F : Type) [Field F] [Algebra F M] (t : M) (f g : E) :=
  adjoin F ({t,intercept t f g} : Set M)

omit [Algebra E M] [Algebra F M] [IsScalarTower F E M] in
theorem pure_tensor_injective {R K : Type} [CommRing R] [Field K]
    (j : E ⊗[F] E →+* R) (ψ : R →+* K) (φ : E ⊗[F] E →+* K)
    (hφ : Function.Injective φ) (he : ∀ a b, ψ (j (a ⊗ₜ[F] b)) = φ (a ⊗ₜ[F] b)) :
    Function.Injective j := by
  have hh (s) : ψ (j s) = φ s := by
    induction s with
    | zero => simp
    | tmul a b => exact he a b
    | add a b h k => rw [map_add,map_add,map_add,h,k]
  exact fun a b h => hφ ((hh a).symm.trans ((congrArg ψ h).trans (hh b)))

theorem section_inclusion [IsAlgClosed F] (hi : AlgebraicIndependent F ![f,g])
    (ht : Transcendental E t) (hm : E⟮t⟯ = ⊤) :
    let D := sectionField F t f g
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
  obtain ⟨K,hK,φ,u,v,hφ,h₁,h₂,h₃⟩ := generic_secants hi ht hm
  have hu (a : F) : u (algebraMap F M a) = v (algebraMap F M a) := by
    have hh := congrArg φ (scalar_tensors F E a)
    simpa only [h₃,map_one,mul_one,one_mul,← IsScalarTower.algebraMap_apply] using hh
  have hv (a : D) : u (algebraMap D M a) = v (algebraMap D M a) := by
    apply tensor_eq_on_adjoin u v hu (s := {t,intercept t f g}) _ a
    rintro _ (rfl|ha)
    · exact h₁
    · rw [Set.mem_singleton_iff.mp ha]; exact h₂
  obtain ⟨ψ,hψ⟩ := tensor_pair_ring u v hv
  apply pure_tensor_injective j ψ φ hφ
  intro a b
  rw [he,hψ,h₃]

end Septic
