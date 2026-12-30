import Septic.QuarticMotionCoefficientDegree
import Septic.QuarticMotionRelativeResidues

/-! Записка 62. §8. Верхняя граница степени проекции в теореме 7. -/
namespace Septic.QuarticMotion
open IntermediateField Module Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {E : IntermediateField k M}
    {a b z u v w : M} {x : Label → M}

variable {V : ValuationSubring M} [Algebra k (Resid V)] {R : IntermediateField k (Resid V)}
    {T : Type} [Field T] {σ : T →+* Resid V}

set_option maxHeartbeats 600000 in
theorem Setting.projection_degree (s : Setting E a b z x)
    (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E)
    (hr : {d | ∃ y ∈ (septicField k a b z x).restrictScalars k, Reduces V y d} =
      (R : Set (Resid V)))
    (hs : {d | ∃ y ∈ (septicField k a b z x).restrictScalars k ⊔ adjoin k (Set.range ![u,v,w]),
      Reduces V y d} = Set.range σ) :
    (adjoin R (Set.range σ) : Set (Resid V)) = Set.range σ ∧
    FiniteDimensional R (adjoin R (Set.range σ)) ∧
    finrank R (adjoin R (Set.range σ)) ≤
      finrank (orientedBase k a b z x) (adjoin (orientedBase k a b z x) (Set.range ![u,v,w])) := by
  let L := septicField k a b z x
  obtain ⟨hf,he⟩ := s.coefficient_degree hu hv hw
  rw [← he]
  apply relative_residues (G:=adjoin L (Set.range ![u,v,w]))
  · ext d
    constructor
    · rintro ⟨y,hy⟩
      have hm : d ∈ (R : Set (Resid V)) := by
        rw [← hr]
        exact ⟨_,y.property,hy⟩
      exact ⟨⟨d,hm⟩,rfl⟩
    rintro ⟨y,rfl⟩
    have hm : (y : Resid V) ∈ (R : Set (Resid V)) := y.property
    rw [← hr] at hm
    obtain ⟨v,hv,hd⟩ := hm
    exact ⟨⟨v,hv⟩,hd⟩
  rw [← restrictScalars_adjoin_eq_sup] at hs
  exact hs

end Septic.QuarticMotion
