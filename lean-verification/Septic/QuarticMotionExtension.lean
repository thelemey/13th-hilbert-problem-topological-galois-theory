import Septic.QuarticMotionLift
import Septic.QuarticMotionUnique

/-! Записка 62. §4. Устойчивость единственности при произвольном алгебраическом расширении. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}
variable (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hd : D ≠ 0) (hy : Function.Injective (values x (quartic u v w)))
    (hs : ∀ l, D (normed (values x (quartic u v w)) 0 1 l) = 0)
include hf hx hd hy hs
variable {N : Type} [Field N] [Algebra M N] [Algebra k N] [IsScalarTower k M N]
    [Algebra.IsAlgebraic M N] {E : Derivation k N N}

variable [CharZero N] [IsAlgClosed k]

theorem unique_after_extension (hE : ExtendsDerivation D E) {u' v' w' : N}
    (h : Flat E (values (algebraMap M N ∘ x) (quartic u' v' w'))) :
    u' = algebraMap M N u ∧ v' = algebraMap M N v ∧ w' = algebraMap M N w := by
  obtain ⟨hf',hx',hd',hy',hs',_⟩ := lift_data hf hx hd hy hs hE
  exact unique_quartic hf' hx' hd' hy' hs' h

theorem extended_kernel (hE : ExtendsDerivation D E) {u' v' w' : N} :
    Second E (algebraMap M N ∘ x) (quartic u' v' w') ↔
      u' = algebraMap M N u ∧ v' = algebraMap M N v ∧ w' = algebraMap M N w := by
  obtain ⟨hf',hx',hd',hy',hs',_⟩ := lift_data hf hx hd hy hs hE
  exact second_quartic hf' hx' hd' hy' hs'

end Septic.QuarticMotion
