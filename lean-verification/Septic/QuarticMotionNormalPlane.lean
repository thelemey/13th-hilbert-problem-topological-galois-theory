import Septic.QuarticMotionNormalCrossings

/-! Записка 62. §9. Подполе плоскости с точным действием из гипотезы теоремы 8. -/
namespace Septic.QuarticMotion
open Finset Motions IntermediateField
open scoped Classical Topology
variable {M : Type} [Field M] [Algebra ℂ M] [CharZero M]
    {a b z : M} {x : Label → M} {e : Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] ℂ}

theorem Setting.normal_crossings_plane {E : IntermediateField ℂ M} {u v w : M} {i j : Label}
    (s : Setting E a b z x) (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E)
    (hr : affRank ℂ (values x (quartic u v w)) 0 1 ≤ 2) (hi : i ≠ j)
    (hs : ∀ e : Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] ℂ,
      let t := e ∘ affineLabel ℂ x
      t i = t j → (univ.image t).card = 4 → NormalCrossingsAt e) :
    ∃ (D : IntermediateField ℂ (RationalPlane ℂ)) (ρ : A7 →* (D ≃ₐ[ℂ] D)),
      D.FG ∧ Algebra.trdeg ℂ D = 2 ∧ Function.Injective ρ ∧
        Nonempty (outputField ℂ x u v w ≃ₐ[ℂ] D) := by
  apply s.crossing_plane hu hv hw hr hi
  intro e t he hf
  exact (hs e he hf).crossing

theorem Setting.sigma_plane {E : IntermediateField ℂ M} {u v w : M}
    (s : Setting E a b z x) (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E)
    (hr : affRank ℂ (values x (quartic u v w)) 0 1 ≤ 2)
    (hs : ∀ e : Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] ℂ,
      let t := e ∘ affineLabel ℂ x
      (univ.image t).card = 4 → NormalCrossingsAt e) :
    ∃ (D : IntermediateField ℂ (RationalPlane ℂ)) (ρ : A7 →* (D ≃ₐ[ℂ] D)),
      D.FG ∧ Algebra.trdeg ℂ D = 2 ∧ Function.Injective ρ ∧
        Nonempty (outputField ℂ x u v w ≃ₐ[ℂ] D) := by
  apply s.normal_crossings_plane hu hv hw hr (show (0 : Label) ≠ 1 by decide)
  intro e t _ hf
  exact hs e hf

end Septic.QuarticMotion
