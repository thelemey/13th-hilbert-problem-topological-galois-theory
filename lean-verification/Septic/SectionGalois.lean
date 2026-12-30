import Septic.SectionPolynomial
import Septic.DiagonalField

/-! Записка 61, §6. Полевой вывод после сечения.
Геометрические входы — конечность M/L, поднятие действия на M
и инвариантность проективной точки коэффициентов. -/
namespace Septic.LinearSection
open Polynomial IntermediateField Module
variable {K L M G : Type} [Field K] [Field L] [Field M] [Group G]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional L M]
    {P : M[X]}

theorem preserve (α : G ≃* (L ≃ₐ[K] L)) (γ : G →* (M ≃ₐ[K] M))
    (h : ∀ g a, γ g (algebraMap L M a) = algebraMap L M (α g a))
    (hc : FixedClass γ P) (hp : 0 < P.natDegree) :
    ∃ E : IntermediateField K M,
      FiniteDimensional K E ∧ finrank K E = finrank L M ∧ MeetInBase K L E M ∧
      adjoin E (Set.range (algebraMap L M)) = ⊤ ∧ IsGalois E M ∧
      (∃ π : G ≃* (M ≃ₐ[E] M), ∀ g z, π g z = γ g z) ∧
      ∃ Q : E[X], Q.Monic ∧ Q.natDegree = P.natDegree ∧ Q.coeff 0 = 0 ∧
        ∀ x y z : M, (aeval z Q - aeval x Q)/(aeval y Q - aeval x Q) =
          (P.eval z - P.eval x)/(P.eval y - P.eval x) := by
  letI : FiniteDimensional K M := FiniteDimensional.trans K L M
  obtain ⟨Q,hq,hd,hz,he⟩ := descend hc hp
  exact ⟨fixedField γ.range,inferInstance,diagonal_degree α γ h,diagonal_meet α γ h,
    diagonal_generate α γ h,galois_fixed _,diagonal_action α γ h,
    Q,hq,hd,hz,same_class hp he⟩

end Septic.LinearSection
