import Septic.QuarticMotionDimensions
import Septic.QuarticMotionInvariant
import Septic.QuarticMotionOriginal

/-! Записка 62. §5. Критерий для направления на полном этапе. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open IntermediateField
variable {K E : IntermediateField k M} {L : IntermediateField K M} {a b z u v : M}

open Module

def Test (D : Derivation k M M) (x : Label → M) (Q : M[X]) : Prop :=
  finrank M (space x (First D x)) = 2 ∧ finrank M (space x (Second D x)) = 1 ∧
  Invariant D x ∧ Second D x Q ∧ Q.natDegree = 4

variable [CharZero M] [IsAlgClosed k]
theorem criterion (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hd : D ≠ 0) (hy : Function.Injective (values x (quartic u v w))) :
    Test D x (quartic u v w) ↔
      (∀ l, D (normed (values x (quartic u v w)) 0 1 l) = 0) ∧
        affRank k (values x (quartic u v w)) 0 1 = 2 := by
  have hj := hy.ne (by decide : (1:Label) ≠ 0)
  constructor
  · rintro ⟨_,hu,h,hp,hq⟩
    have hh := invariant_flat hu h hp (by omega)
    exact ⟨hh.ratios 0 1,(rank_iff hf hx hq hj).2.mpr ⟨D,hd,hh⟩⟩
  rintro ⟨hs,_⟩
  obtain ⟨h₁,h₂⟩ := dimensions hf hx hd hy hs
  refine ⟨h₁,h₂,?_,(flat_of_ratios hj hs).second (quartic_degree ..).le,quartic_degree ..⟩
  exact invariant_line (fun _ => second_kernel hf hx hd hy hs) (by rw [normalize_values];exact hs)

theorem Setting.criterion (s : Setting E a b z x) (hd : D ≠ 0) (hu : u ∈ E) (hv : v ∈ E)
    (hw : w ∈ E) :
    Test D x (quartic u v w) ↔
      (∀ l, D (normed (values x (quartic u v w)) 0 1 l) = 0) ∧
        affRank k (values x (quartic u v w)) 0 1 = 2 :=
  QuarticMotion.criterion s.family s.labels hd (s.outputs hu hv hw).2

end Septic.QuarticMotion
