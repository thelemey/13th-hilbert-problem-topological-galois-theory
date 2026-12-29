import Septic.MarkedSymmetry
import Septic.LiftedChange
import Septic.TorsionStage

/-! Записка 49, §7. Совместный перенос отмеченных точек и кручения
через выбранную над алгебраическим замыканием короткую модель. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Deformation
open scoped Classical
variable {M : Type} [Field M]
variable {B F : Type} [Field B] [Algebra B M] [Field F] [Algebra F M]
    [CharZero B] [CharZero M] {S : WeierstrassCurve B} [S.IsElliptic]
    {C : VariableChange M} {V A : WeierstrassCurve M}

theorem lifted_marked [V.IsElliptic] [A.IsElliptic]
    (h₀ : S.j ≠ 0) (h₁ : S.j ≠ 1728) (hs : S.baseChange M = A)
    (hv : (model S.j).baseChange M = V) (hc : C • A = V)
    (p : Label → M × M) (hp : ∀ i, A.toAffine.Nonsingular (p i).1 (p i).2)
    (h : ∀ g : A7, ∃ σ : M ≃ₐ[B] M,
      (∀ i, (σ (p i).1,σ (p i).2) = p (g • i)) ∧
        (∀ x : M, IsAlgebraic F x → IsAlgebraic F (σ x)) ∧
        ∀ Q : Points S M, TwoPrimary Q → Point.map σ.toAlgHom Q = Q)
    (hf : algebraicClosure F M = ⊥) :
    Lifted F (fun i => changeEquiv hc (Point.some (hp i))) := by
  subst A
  apply lifted_change (P := fun i => Point.some (hp i)) h₀ h₁ hv hc _ hf
  intro g
  obtain ⟨σ,hσ,ha,htor⟩ := h g
  refine ⟨σ,fun i => ?_,ha,htor⟩
  rw [Point.map_some,Point.some.injEq]
  exact ⟨congrArg Prod.fst (hσ i),congrArg Prod.snd (hσ i)⟩

end Septic.Diagram
