import Septic.MotionsCutBertini
import Septic.MotionsRestrictEmbedding
import Septic.AlgebraicTransport

/-! Записка 61. §6. Вложение, сохраняющее матрицу, продолжается с фиксацией всех алгебраических над ней констант. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField
variable {F N Ω I J : Type} [Field F] [Field N] [Field Ω] [Algebra F N] [Algebra F Ω]
    [Algebra N Ω] [IsScalarTower F N Ω] {A : I × J → N}

theorem MatrixIntegral.extend [CharZero N] (h : MatrixIntegral F A)
    (f : N →ₐ[F] Ω) (hf : f ∘ A = algebraMap N Ω ∘ A) :
    ∃ (T : IntermediateField N Ω) (g : T →+* Ω),
      (∀ a : N, g (algebraMap N T a) = f a) ∧
      ∀ b : Ω, IsAlgebraic (cutBase F (algebraMap N Ω ∘ A)) b →
        ∃ t : T, t.val = b ∧ g t = b := by
  let D := adjoin F (Set.range A)
  letI : Algebra D Ω := ((algebraMap N Ω).comp (algebraMap D N)).toAlgebra
  letI : IsScalarTower D N Ω := IsScalarTower.of_algebraMap_eq
    (R:=D) (S:=N) (A:=Ω) fun _ => rfl
  have he : f.comp D.val = (IsScalarTower.toAlgHom F N Ω).comp D.val := by
    apply adjoin_algHom_ext
    rintro _ ⟨i,rfl⟩
    exact congrFun hf i
  let u : N →ₐ[D] Ω := ⟨f.toRingHom,fun a => DFunLike.congr_fun he a⟩
  obtain ⟨T,g,hg,hs⟩ := extend_constant_embedding h.closed u
  refine ⟨T,g,hg,fun b hb => hs b (algebraic_adjoin_of (E:=F) ?_ ?_ hb)⟩
  · intro a
    rw [IsScalarTower.algebraMap_apply F N Ω]
    exact isAlgebraic_algebraMap (A:=Ω) (⟨_,D.algebraMap_mem a⟩ : D)
  rintro _ ⟨i,rfl⟩
  exact isAlgebraic_algebraMap (A:=Ω) (⟨A i,subset_adjoin F _ (Set.mem_range_self i)⟩ : D)

end Septic.Motions
