import Septic.MotionsMatrixConstants
import Septic.ExtendConstants

/-! Записка 61. §6. Продолжение автоморфизма, сохраняющего матрицу, с фиксацией всех алгебраических над ней констант. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField
variable {F N Ω I J : Type} [Field F] [Field N] [Field Ω] [Algebra F N] [Algebra F Ω]
    [Algebra N Ω] [IsScalarTower F N Ω] {A : I × J → N}

theorem MatrixIntegral.automorphism [CharZero N] [IsAlgClosed Ω]
    (h : MatrixIntegral F A) (σ : N ≃ₐ[F] N) (hs : σ ∘ A = A) :
    ∃ τ : Ω ≃+* Ω,
      (∀ a : N, τ (algebraMap N Ω a) = algebraMap N Ω (σ a)) ∧
      ∀ b : Ω, IsAlgebraic (cutBase F (algebraMap N Ω ∘ A)) b → τ b = b := by
  let D := adjoin F (Set.range A)
  letI : Algebra D Ω := ((algebraMap N Ω).comp (algebraMap D N)).toAlgebra
  letI := IsScalarTower.of_algebraMap_eq (R:=D) (S:=N) (A:=Ω) fun _ => rfl
  have he : σ.toAlgHom.comp D.val = D.val := by
    apply adjoin_algHom_ext
    rintro _ ⟨i,rfl⟩
    exact congrFun hs i
  have hc (a : D) : σ.toRingEquiv (algebraMap D N a) = algebraMap D N a :=
    DFunLike.congr_fun he a
  obtain ⟨τ,hτ,ht⟩ := extend_constants (C:=D) (M:=N) (Ω:=Ω) h.closed (AlgEquiv.ofRingEquiv hc)
  refine ⟨τ,hτ,fun b hb => ht b (algebraic_adjoin_of (E:=F) ?_ ?_ hb)⟩
  · intro a
    rw [IsScalarTower.algebraMap_apply F N Ω]
    exact isAlgebraic_algebraMap (A:=Ω) (⟨_,D.algebraMap_mem a⟩ : D)
  rintro _ ⟨i,rfl⟩
  exact isAlgebraic_algebraMap (A:=Ω) (⟨A i,subset_adjoin F _ (Set.mem_range_self i)⟩ : D)

end Septic.Motions
