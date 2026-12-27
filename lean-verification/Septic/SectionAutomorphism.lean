import Septic.BertiniPencil
import Septic.ExtendConstants

/-! Записка 44, §9. Автоморфизм поля рациональной функции, сохраняющий
наклон и свободный член, продолжается с фиксацией всех элементов,
алгебраических над полем сечения. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F E M Ω : Type} [Field F] [IsAlgClosed F] [Field E] [Field M] [Field Ω]
    [CharZero M] [IsAlgClosed Ω] [Algebra F E] [Algebra E M] [Algebra F M]
    [IsScalarTower F E M] [Algebra M Ω] {t : M} {f g : E}

theorem section_automorphism (hi : AlgebraicIndependent F ![f,g])
    (ht : Transcendental E t) (hm : E⟮t⟯ = ⊤)
    (σ : M ≃ₐ[F] M) (h₁ : σ t = t) (h₂ : σ (intercept t f g) = intercept t f g) :
    let D := sectionField F t f g
    letI : Algebra D Ω := ((algebraMap M Ω).comp (algebraMap D M)).toAlgebra
    ∃ τ : Ω ≃+* Ω, (∀ a : M, τ (algebraMap M Ω a) = algebraMap M Ω (σ a)) ∧
      ∀ b : Ω, IsAlgebraic D b → τ b = b := by
  intro D
  letI : IsScalarTower D M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have he (a : D) : σ.toRingEquiv (algebraMap D M a) = algebraMap D M a := by
    apply tensor_eq_on_adjoin σ.toRingEquiv.toRingHom (RingHom.id M) (F := F)
      (fun z => σ.commutes z) (s := {t,intercept t f g}) _ a
    rintro _ (rfl|ha)
    · exact h₁
    · rw [Set.mem_singleton_iff.mp ha]; exact h₂
  exact extend_constants (Ω := Ω) (bertini_pencil hi ht hm) (AlgEquiv.ofRingEquiv he)

end Septic
