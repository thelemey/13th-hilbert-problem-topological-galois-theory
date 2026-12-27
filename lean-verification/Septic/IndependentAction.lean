import Septic.RegularTensor
import Mathlib.FieldTheory.Normal.Basic

/-! Записка 42, §§3–4. В регулярном расширении M/C автоморфизм M
продолжается с тождественным действием на алгебраических константах. -/
namespace Septic
open IntermediateField
open scoped TensorProduct

variable {C E M K Ω : Type} [Field C] [Field E] [Field M] [Field K] [Field Ω]
    [Algebra C E] [Algebra C M] [Algebra E M] [IsScalarTower C E M]
    [Algebra C Ω] [Algebra M Ω] [IsScalarTower C M Ω]
    [Algebra E Ω] [IsScalarTower E M Ω] [Normal E Ω] [CharZero C]

theorem independent_action [Algebra C K] [Algebra.IsAlgebraic C K]
    (hc : algebraicClosure C M = ⊥) (f : K →ₐ[C] Ω) (τ : M ≃ₐ[E] M) :
    ∃ σ : Ω ≃ₐ[E] Ω, (∀ a, σ (algebraMap M Ω a) = algebraMap M Ω (τ a)) ∧
      ∀ b, σ (f b) = f b := by
  classical
  let T := M ⊗[C] K
  letI : Field T := (regular_tensor_field hc K).toField
  let v : T →ₐ[M] Ω := tensorEval M f
  letI : Algebra T Ω := v.toRingHom.toAlgebra
  let et := ((algebraMap M T).comp (algebraMap E M)).toAlgebra
  letI : Algebra E T := et
  letI : SMul E T := et.toSMul
  letI : IsScalarTower E T Ω := IsScalarTower.of_algebraMap_eq fun a =>
    (IsScalarTower.algebraMap_apply E M Ω a).trans (v.commutes _).symm
  let t := Algebra.TensorProduct.congr (τ.restrictScalars C) (AlgEquiv.refl : K ≃ₐ[C] K)
  have he (a : E) : t (algebraMap E T a) = algebraMap E T a := by
    change τ (algebraMap E M a) ⊗ₜ[C] (1 : K) = algebraMap E M a ⊗ₜ[C] (1 : K)
    rw [τ.commutes]
  let e : T ≃ₐ[E] T := AlgEquiv.ofRingEquiv (f := t.toRingEquiv) he
  let σ := e.liftNormal Ω
  have hh (a : M) (b : K) :
      σ (algebraMap M Ω a * f b) = algebraMap M Ω (τ a) * f b :=
    e.liftNormal_commutes Ω (a ⊗ₜ[C] b)
  exact ⟨σ,fun a => by simpa using hh a 1,fun b => by simpa using hh 1 b⟩

theorem independent_constants (hc : algebraicClosure C M = ⊥) (τ : M ≃ₐ[E] M) :
    ∃ σ : Ω ≃ₐ[E] Ω, (∀ a, σ (algebraMap M Ω a) = algebraMap M Ω (τ a)) ∧
      ∀ b, IsAlgebraic C b → σ b = b := by
  obtain ⟨σ,hm,hk⟩ := independent_action hc (algebraicClosure C Ω).val τ
  exact ⟨σ,hm,fun b hb => hk ⟨b,mem_algebraicClosure_iff.mpr hb⟩⟩

end Septic
