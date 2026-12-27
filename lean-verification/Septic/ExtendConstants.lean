import Septic.ProductInside
import Septic.AmbientAutomorphism

/-! Записка 44, §9. При регулярности поля над базой автоморфизм,
фиксирующий базу, продолжается с фиксацией всех алгебраических
констант в заданном алгебраически замкнутом надполе. -/
namespace Septic
open IntermediateField
open scoped TensorProduct
variable {C M Ω : Type} [Field C] [CharZero C] [Field M] [Field Ω] [IsAlgClosed Ω]
    [Algebra C M] [Algebra C Ω] [Algebra M Ω] [IsScalarTower C M Ω]

theorem extend_constants (hc : algebraicClosure C M = ⊥) (σ : M ≃ₐ[C] M) :
    ∃ τ : Ω ≃+* Ω, (∀ a : M, τ (algebraMap M Ω a) = algebraMap M Ω (σ a)) ∧
      ∀ b : Ω, IsAlgebraic C b → τ b = b := by
  let D := algebraicClosure C Ω
  obtain ⟨T,e,_,he⟩ := tensor_inside hc D.val
  obtain ⟨γ,hγ⟩ := tensor_pair e σ (AlgEquiv.refl : D ≃ₐ[C] D)
  obtain ⟨τ,hτ⟩ := extend_ambient (M := Ω) γ.toRingEquiv
  have hh (a : M) (b : D) : τ (algebraMap M Ω a * b.val) =
      algebraMap M Ω (σ a) * b.val := by
    have hu : τ (e (a ⊗ₜ[C] b) : Ω) = (γ (e (a ⊗ₜ[C] b)) : Ω) :=
      hτ (e (a ⊗ₜ[C] b))
    rw [hγ,he,he] at hu
    exact hu
  refine ⟨τ,fun a => ?_,fun b hb => ?_⟩
  · simpa only [OneMemClass.coe_one,mul_one] using hh a 1
  · simpa only [map_one,one_mul] using hh 1 (⟨b,mem_algebraicClosure_iff.mpr hb⟩ : D)

end Septic
