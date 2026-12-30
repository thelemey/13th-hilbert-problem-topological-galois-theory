import Septic.QuarticMotionExactBranch
import Septic.HasseRestrictPlace

/-! Записка 62. §9. Совместное вложение поля и его поля вычетов. -/
namespace Septic.QuarticMotion
open Polynomial IntermediateField
open scoped Classical
variable {L M N : Type} [Field L] [Field M] [Field N] [Algebra L M] [Algebra L N]
    {V : ValuationSubring M} {W : ValuationSubring N} {x : M}
open HasseWitt Finset
variable {k : Type} [Field k] [Infinite k] [Algebra k (Resid W)] [FiniteDimensional L M]

open IsLocalRing

theorem residue_of_comap (f : M →+* N) (he : V = W.comap f) :
    ∃ j : Resid V →+* Resid W, ∀ a b, Reduces V a b → Reduces W (f a) (j b) := by
  letI : Algebra M N := f.toAlgebra
  subst V
  letI := restrict_local M W
  let j := ResidueField.map (restrictInclusion M W)
  have hj : ExtendsPlace (restrictPlace M W) W j :=
    fun u => ⟨restrictInclusion M W u,rfl,rfl⟩
  exact ⟨j,fun _ _ h => hj.map h⟩

theorem SameBase.branch_residue (h : SameBase L V W) (hs : AllBranches L M N)
    (hl : BaseLifts L k W) :
    ∃ (φ : M →ₐ[L] N) (j : Resid V →+* Resid W),
      V = W.comap φ.toRingHom ∧ ∀ a b, Reduces V a b → Reduces W (φ a) (j b) := by
  obtain ⟨φ,hφ⟩ := h.exact_branch hs hl
  obtain ⟨j,hj⟩ := residue_of_comap φ.toRingHom hφ
  exact ⟨φ,j,hφ,hj⟩

end Septic.QuarticMotion
