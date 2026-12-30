import Septic.QuarticMotionTestDescent
import Septic.QuarticMotionMonic

/-! Записка 62. §5. Критерий для направления без заранее выбранного решения. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open IntermediateField
variable {K E : IntermediateField k M} {L : IntermediateField K M} {a b z u v : M}

variable [CharZero M] [IsAlgClosed k]

theorem direction_test (s : Setting E a b z x) (h : Defined D E a b z) :
    (∃ Q, Test D x Q) ↔
      ∃ u v w : M, u ∈ E ∧ v ∈ E ∧ w ∈ E ∧
        (∀ l, D (normed (values x (quartic u v w)) 0 1 l) = 0) ∧
        affRank k (values x (quartic u v w)) 0 1 = 2 := by
  constructor
  · rintro ⟨Q,_,h₁,hi,hQ,hd⟩
    have hh := invariant_flat h₁ hi hQ (by omega)
    obtain ⟨r,d,u,v,w,hr,he⟩ := monic_quartic hd
    rw [he] at hh
    have hy := remove_affine hh hr
    obtain ⟨hu,hv,hw⟩ := test_descent s h h₁ hy
    have hj := (s.outputs hu hv hw).2.ne (by decide : (1:Label) ≠ 0)
    exact ⟨u,v,w,hu,hv,hw,hy.ratios 0 1,
      (rank_iff s.family s.labels (quartic_degree ..) hj).2.mpr ⟨D,h.nonzero,hy⟩⟩
  rintro ⟨u,v,w,hu,hv,hw,hs,hr⟩
  exact ⟨_,(s.criterion h.nonzero hu hv hw).mpr ⟨hs,hr⟩⟩

end Septic.QuarticMotion
