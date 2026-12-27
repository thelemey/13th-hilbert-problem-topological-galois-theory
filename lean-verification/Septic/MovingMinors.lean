import Septic.MovingNormals
import Septic.RegularExtension

/-! Записка 47, §§7–8. Все определители сохраняются
при одновременном переходе от нулевых скоростей к независимым. -/
namespace Septic.Diagram
variable {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N]
    [Algebra M N] {d : Fin 3 → Derivation k M M}
    {δ : Fin 3 → Derivation k N N} {v : Label → N} {a b c u : M}
    {x T : Label → M} {U W : Form M} {z : Row M}

theorem GradientLift.family_left (g : GradientLift d δ v) (U W : Form M) (z : Row M) (i : Fin 3) :
    let φ := algebraMap M N
    RowLift v (familyR δ (mapForm φ U) (mapForm φ W) (φ ∘ z) i) (familyR d U W z i) := by
  intro φ
  rw [familyR,Function.comp_apply,← map_member]
  exact g.kernel (transpose (member U W (z i)))

theorem GradientLift.family_right (g : GradientLift d δ v) (U W : Form M) (z : Row M) (i : Fin 3) :
    let φ := algebraMap M N
    RowLift v (familyS δ (mapForm φ U) (mapForm φ W) (φ ∘ z) i) (familyS d U W z i) := by
  intro φ
  rw [familyS,Function.comp_apply,← map_member]
  exact g.kernel (member U W (z i))

theorem GradientLift.minors (g : GradientLift d δ v) (hi : AlgebraicIndependent M v)
    (h : NonzeroJacobians d U W z) :
    let φ := algebraMap M N
    NonzeroJacobians δ (mapForm φ U) (mapForm φ W) (φ ∘ z) := by
  intro φ
  refine ⟨(lift_det (g.moduleJ U W z)).nonzero hi h.j,
    (lift_det (g.family_right U W z)).nonzero hi h.s,
    (lift_det (g.family_left U W z)).nonzero hi h.r,?_⟩
  intro i l n hn
  exact ((g.moduleJ U W z i).pair
    ((g.moduleJ U W z l).normal (g.moduleMu U W z n))).nonzero hi (h.mixed i l n hn)

theorem GradientLift.plane (g : GradientLift d δ v) (hi : AlgebraicIndependent M v)
    (h : OnPlane d u U W z) :
    let φ := algebraMap M N
    OnPlane δ (φ u) (mapForm φ U) (mapForm φ W) (φ ∘ z) := by
  intro φ
  have hu : RowLift v (gradientRow δ (φ u)) (gradientRow d u) := g u
  exact ⟨fun i => (hu.pair (g.family_right U W z i)).nonzero hi (h.s i),
    fun i => (hu.pair (g.family_left U W z i)).nonzero hi (h.r i),
    fun i l hn => (hu.pair ((g.moduleJ U W z i).normal
      (g.moduleJ U W z l))).nonzero hi (h.j i l hn)⟩

end Septic.Diagram
