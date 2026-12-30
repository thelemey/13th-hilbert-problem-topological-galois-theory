import Septic.QuarticMotionBranchResidue
import Septic.QuarticMotionJet
import Mathlib.RingTheory.Localization.FractionRing

/-! Записка 62. §9. Переход к рациональной плоскости с сохранением поля констант. -/
namespace Septic.QuarticMotion
open HasseWitt IntermediateField
open scoped Classical
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M] [Algebra L M]
    [IsScalarTower k L M] {V : ValuationSubring M}

abbrev RationalPlane (k : Type) [Field k] := FractionRing (MvPolynomial (Fin 2) k)

def RationalSplitting (k L : Type) [Field k] [Field L] [Algebra k L] [Algebra L M]
    (V : ValuationSubring M) : Prop :=
  ∃ (N : Type) (_ : Field N) (_ : Algebra L N) (W : ValuationSubring N) (r : k →+* Resid W),
    letI : Algebra k (Resid W) := r.toAlgebra
    SameBase L V W ∧ AllBranches L M N ∧
      (∀ c : k, Reduces W (algebraMap L N (algebraMap k L c)) (r c)) ∧
      Nonempty (Resid W →ₐ[k] RationalPlane k)

theorem RationalSplitting.residue [Infinite k] [FiniteDimensional L M] [Algebra k (Resid V)]
    (h : RationalSplitting k L V) (hb : OverBase V (algebraMap k (Resid V))) :
    Nonempty (Resid V →ₐ[k] RationalPlane k) := by
  obtain ⟨N,_,_,W,r,he,hs,hr,⟨j⟩⟩ := h
  letI : Algebra k (Resid W) := r.toAlgebra
  have hl : BaseLifts L k W := fun c => ⟨algebraMap k L c,hr c⟩
  obtain ⟨φ,i,_,hi⟩ := he.branch_residue hs hl
  have hc (c : k) : i (algebraMap k (Resid V) c) = algebraMap k (Resid W) c := by
    have hu := hi _ _ (hb c)
    rw [IsScalarTower.algebraMap_apply k L M,AlgHom.commutes] at hu
    exact hu.unique (hr c)
  let f : Resid V →ₐ[k] Resid W := { i with commutes' := hc }
  exact ⟨j.comp f⟩

end Septic.QuarticMotion
