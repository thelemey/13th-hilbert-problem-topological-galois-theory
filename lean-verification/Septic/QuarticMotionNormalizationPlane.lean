import Mathlib.Analysis.Complex.Polynomial.Basic
import Septic.QuarticMotionNormalizationSplit
import Septic.QuarticMotionKummerPlane

/-! Записка 62. §9. Подполе рациональной плоскости из локальных карт нормализации. -/
namespace Septic.QuarticMotion
open IntermediateField Module Motions Finset
open scoped Classical
variable {M : Type} [Field M] [Algebra ℂ M] [CharZero M] {E : IntermediateField ℂ M}
    {a b z u v w : M} {x : Label → M} {i j : Label}

def ChartsAtPair (L : IntermediateField ℂ M) (x : Label → M) (i j : Label) : Prop :=
  ∀ e : Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] ℂ,
    let t := e ∘ affineLabel ℂ x
    t i = t j → (univ.image t).card = 4 → Nonempty (NormalizationChart L e)

theorem Setting.chart_plane (s : Setting E a b z x) (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E)
    (hr : affRank ℂ (values x (quartic u v w)) 0 1 ≤ 2) (hi : i ≠ j)
    (hs : ChartsAtPair ((septicField ℂ a b z x).restrictScalars ℂ) x i j) :
    ∃ (D : IntermediateField ℂ (RationalPlane ℂ)) (ρ : A7 →* (D ≃ₐ[ℂ] D)),
      D.FG ∧ Algebra.trdeg ℂ D = 2 ∧ Function.Injective ρ ∧
        Nonempty (outputField ℂ x u v w ≃ₐ[ℂ] D) := by
  let L := (septicField ℂ a b z x).restrictScalars ℂ
  letI : FiniteDimensional L M := s.finite_stage
  apply s.kummer_plane hu hv hw hr hi
  intro e t ht hf
  obtain ⟨H⟩ := hs e ht hf
  exact H.affine (Set.finite_range _) (marked_field ℂ s.labels)

end Septic.QuarticMotion
