import Septic.GeometricCriterion

/-! Записка 39, §§2–3. Спектры координатных колец. Для связности
достаточно вложения в поле функций. Для обратного направления
достаточно наличия всех алгебраических констант в кольце. -/
namespace Septic
open IntermediateField Module
open scoped TensorProduct IntermediateField

def AffineConnected (C R : Type) [Field C] [CommRing R] [Algebra C R] : Prop :=
  ConnectedSpace (PrimeSpectrum (R ⊗[C] AlgebraicClosure C))

variable {C E R S : Type} [Field C] [Field E] [CommRing R] [CommRing S]
    [Algebra C E] [Algebra C R] [Algebra C S]

theorem tensor_injection (j : R →ₐ[C] S) (hj : Function.Injective j)
    (K : Type) [Field K] [Algebra C K] :
    Function.Injective (Algebra.TensorProduct.map j (AlgHom.id C K)) :=
  TensorProduct.map_injective_of_flat_flat j.toLinearMap (LinearMap.id : K →ₗ[C] K)
    hj Function.injective_id

variable [CharZero C]

theorem affine_connected_of_field (j : R →ₐ[C] E) (hj : Function.Injective j)
    (hc : GeomConnected C E) : AffineConnected C R := by
  let K := AlgebraicClosure C
  haveI := regular_tensor_domain (geomConnected_iff.mp hc) K
  letI : IsDomain (R ⊗[C] K) :=
    Function.Injective.isDomain _ (tensor_injection j hj K)
  unfold AffineConnected
  infer_instance

theorem affine_connected_iff (j : R →ₐ[C] E) (hj : Function.Injective j)
    (hconst : ∀ x : E, IsAlgebraic C x → x ∈ j.range) :
    AffineConnected C R ↔ GeomConnected C E := by
  refine ⟨?_,affine_connected_of_field j hj⟩
  intro h
  rw [geomConnected_iff]
  apply eq_bot_iff.mpr
  intro x hx
  by_contra hn
  let K := AlgebraicClosure C
  let B := C⟮x⟯
  letI : FiniteDimensional C B := adjoin.finiteDimensional (mem_algebraicClosure_iff'.mp hx)
  have hb : 1 < finrank C B := by
    have hh := finrank_pos (R := C) (M := B)
    have hh' : finrank C B ≠ 1 := fun he =>
      hn ((IntermediateField.finrank_eq_one_iff.mp he : B = ⊥) ▸
        (show x ∈ B from mem_adjoin_simple_self C x))
    omega
  have hl (b : B) : B.val b ∈ j.range :=
    hconst b (IntermediateField.isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic b))
  let p := (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp (B.val.codRestrict j.range hl)
  have hp : Function.Injective p := by
    intro a b hab
    have he (a : B) : j (p a) = a := congrArg Subtype.val
      ((AlgEquiv.ofInjective j hj).apply_symm_apply (B.val.codRestrict j.range hl a))
    exact Subtype.ext ((he a).symm.trans ((congrArg j hab).trans (he b)))
  obtain ⟨e⟩ := split_tensor K (show finrank C B = finrank C B from rfl)
  let g := Algebra.TensorProduct.map p (AlgHom.id C K)
  let w := Algebra.TensorProduct.comm C K B
  exact disconnected_of_product hb
    (g.toRingHom.comp (w.toRingEquiv.toRingHom.comp e.symm.toRingEquiv.toRingHom))
    ((tensor_injection p hp K).comp (w.injective.comp e.symm.injective)) h

theorem normal_affine_connected (C R E : Type) [Field C] [CommRing R] [Field E]
    [Algebra C R] [Algebra C E] [Algebra R E] [IsScalarTower C R E]
    [CharZero C] [IsFractionRing R E] [IsIntegrallyClosed R] :
    AffineConnected C R ↔ GeomConnected C E := by
  apply affine_connected_iff (IsScalarTower.toAlgHom C R E) (IsFractionRing.injective R E)
  intro x hx
  exact IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral R x from hx.isIntegral.tower_top)

theorem normalization_connected (C R E : Type) [Field C] [CommRing R] [Field E]
    [Algebra C R] [Algebra C E] [Algebra R E] [IsScalarTower C R E] [CharZero C] :
    AffineConnected C (integralClosure R E) ↔ GeomConnected C E := by
  apply affine_connected_iff ((integralClosure R E).val.restrictScalars C)
    Subtype.val_injective
  intro x hx
  exact ⟨⟨x,show IsIntegral R x from hx.isIntegral.tower_top⟩,rfl⟩

end Septic
