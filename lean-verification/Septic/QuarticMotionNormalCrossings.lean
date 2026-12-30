import Septic.QuarticMotionCrossingPlane
import Septic.QuarticMotionDiscGenerators
import Septic.QuarticMotionSmallParametrization
import Septic.QuarticMotionOffDisc

/-! Записка 62. §9. Аналитическое условие нормальных пересечений на исходном пространстве меток. -/
namespace Septic.QuarticMotion
open Finset Motions IntermediateField
open scoped Classical Topology
variable {M : Type} [Field M] [Algebra ℂ M] [CharZero M]
    {a b z : M} {x : Label → M} {e : Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] ℂ}

def NormalCrossingsAt (e : Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] ℂ) : Prop :=
  ∃ (U : Set (Fin 3 → ℂ)) (χ : (Fin 3 → ℂ) → Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] ℂ)
      (g : (Label → ℂ) → Fin 3 → ℂ),
    U ∈ 𝓝 0 ∧ χ 0 = e ∧
    (∀ u ∈ U, DifferentiableAt ℂ (fun v => χ v ∘ affineLabel ℂ x) u) ∧
    DifferentiableAt ℂ g (e ∘ affineLabel ℂ x) ∧
    (∀ᶠ u in 𝓝 0, g (χ u ∘ affineLabel ℂ x) = u) ∧ OffAxes χ M U

omit [CharZero M] in
theorem NormalCrossingsAt.crossing (h : NormalCrossingsAt e) : CrossingAt e := by
  obtain ⟨U,χ,g,ho,h₀,hf,hg,hgf,hu⟩ := h
  obtain ⟨c,hn,hc⟩ := shrink_disc ho
  have hr : RegularOnChart χ U := regular_on_generators fun i u hv =>
    (differentiableAt_pi.mp (hf u hv)) i
  have hsc : InChart c U := hc
  refine ⟨discMap hr hsc,⟨?_⟩,hu.unbranched hr hsc hn⟩
  subst e
  obtain ⟨D,hd,ht,hi⟩ := small_parametrization ho hf hg hgf hsc hn
  exact ⟨fun v => χ (c • v) ∘ affineLabel ℂ x,D,hd,by simp only [smul_zero],ht,hi,fun _ _ => rfl⟩

end Septic.QuarticMotion
