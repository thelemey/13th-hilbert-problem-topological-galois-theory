import Septic.QuarticMotionImmersion
import Septic.QuarticMotionAssembleChart
import Septic.QuarticMotionNormalizationPlane

/-! Записка 62. §9. Следствие отсутствия ветвления вне координатных плоскостей в карте ранга три. -/
namespace Septic.QuarticMotion
open Finset Motions IntermediateField
open scoped Classical
variable {M : Type} [Field M] [Algebra ℂ M] [CharZero M]
    {a b z : M} {x : Label → M} {e : Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] ℂ}
    {α : Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] boundedAlgebra}

def CrossingAt (e : Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] ℂ) : Prop :=
  ∃ α : Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] boundedAlgebra,
    ImmersedAt e α ∧ Unbranched α.toRingHom M

def CrossingsAtPair (x : Label → M) (i j : Label) : Prop :=
  ∀ e : Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] ℂ,
    let t := e ∘ affineLabel ℂ x
    t i = t j → (univ.image t).card = 4 → CrossingAt e

theorem CrossingAt.chart {L : IntermediateField ℂ M} [FiniteDimensional L M]
    (h : CrossingAt e) (hL : L = labelField ℂ x) (hx : RootLabels a b z x)
    (hf : (univ.image (e ∘ affineLabel ℂ x)).card = 4) :
    Nonempty (NormalizationChart L e) := by
  letI : IsNoetherianRing (Algebra.adjoin ℂ (Set.range x)) :=
    isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨_,Set.finite_range x,rfl⟩)
  obtain ⟨α,hi,hu⟩ := h
  obtain ⟨l,hl⟩ := hi.first hx hf
  exact hu.assemble hl (affine_fractions hL).1 (affine_fractions hL).2

theorem Setting.crossing_plane {E : IntermediateField ℂ M} {u v w : M} {i j : Label}
    (s : Setting E a b z x) (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E)
    (hr : affRank ℂ (values x (quartic u v w)) 0 1 ≤ 2) (hi : i ≠ j)
    (hs : CrossingsAtPair x i j) :
    ∃ (D : IntermediateField ℂ (RationalPlane ℂ)) (ρ : A7 →* (D ≃ₐ[ℂ] D)),
      D.FG ∧ Algebra.trdeg ℂ D = 2 ∧ Function.Injective ρ ∧
        Nonempty (outputField ℂ x u v w ≃ₐ[ℂ] D) := by
  let L := (septicField ℂ a b z x).restrictScalars ℂ
  letI : FiniteDimensional L M := s.finite_stage
  apply s.chart_plane hu hv hw hr hi
  intro e t ht hf
  exact (hs e ht hf).chart (marked_field ℂ s.labels) s.labels hf

end Septic.QuarticMotion
