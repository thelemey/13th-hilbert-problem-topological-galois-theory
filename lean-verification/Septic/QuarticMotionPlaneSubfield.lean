import Septic.QuarticMotionFaithfulRatios
import Septic.QuarticMotionPlaneDominates

/-! Записка 62. §9. Конечнопорождённое подполе плоскости с точным действием A₇. -/
namespace Septic.QuarticMotion
open IntermediateField Module Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {E : IntermediateField k M}
    {a b z u v w : M} {x : Label → M}
open Finset
variable {i j : Label} [CharZero k] [CharZero M] [IsAlgClosed k]

theorem Setting.plane_subfield (s : Setting E a b z x) (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E)
    (hr : affRank k (values x (quartic u v w)) 0 1 ≤ 2) (hi : i ≠ j)
    (hs : SplitsAtPair ((septicField k a b z x).restrictScalars k) x i j) :
    ∃ (D : IntermediateField k (RationalPlane k)) (ρ : A7 →* (D ≃ₐ[k] D)),
      D.FG ∧ Algebra.trdeg k D = 2 ∧ Function.Injective ρ ∧
        Nonempty (outputField k x u v w ≃ₐ[k] D) := by
  obtain ⟨hg,hy⟩ := s.outputs hu hv hw
  obtain ⟨τ,hτ,_⟩ := faithful_ratios hg hy
  obtain ⟨ht,⟨f⟩⟩ := s.plane_dominates hu hv hw hr hi hs
  let e := AlgEquiv.ofInjectiveField f
  refine ⟨f.fieldRange,e.autCongr.toMonoidHom.comp τ,?_,e.trdeg_eq.symm.trans ht,
    e.autCongr.injective.comp hτ,⟨e⟩⟩
  let y := normed (values x (quartic u v w)) 0 1
  rw [AlgHom.fieldRange_eq_map,← labelIn_generate k y,adjoin_map]
  exact fg_adjoin_of_finite ((Set.finite_range _).image f)

end Septic.QuarticMotion
