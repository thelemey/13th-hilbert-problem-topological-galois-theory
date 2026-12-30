import Septic.QuarticMotionFinitePoint
import Septic.QuarticMotionFromTangent
import Mathlib.RingTheory.Adjoin.FG

/-! Записка 62. §8. Критерий для поля конечного набора координат. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {K M : Type} [Field K] [Field M] [Algebra K M] {V : ValuationSubring M}
    {ρ : K →+* Resid V} {h x y : M} {s : Set M} {a b : K} {n m : ℤ}

theorem finite_uniform (hs : s.Finite)
    (hb : ∀ a : K, Reduces V (algebraMap K M a) (ρ a))
    (hr : ∀ x ∈ s, ∃ t, Reduces V x (ρ t))
    (hh : h ≠ 0) (h₀ : Reduces V h 0) (hm : h ∈ Algebra.adjoin K s)
    (ht : ∀ e : Algebra.adjoin K s →ₐ[K] K,
      (∀ x : Algebra.adjoin K s, Reduces V (x : M) (ρ (e x))) →
      ∀ D : Algebra.adjoin K s →ₗ[K] K, AtPoint e D → D ⟨h,hm⟩ = 0 →
        ∀ x : Algebra.adjoin K s, (x : M) ∈ s → D x = 0) :
    Uniform ρ h (adjoin K s) := by
  letI : IsNoetherianRing (Algebra.adjoin K s) :=
    isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨s,hs,rfl⟩)
  obtain ⟨e,he⟩ := point_specialization hb hr
  let H : Algebra.adjoin K s := ⟨h,hm⟩
  have hn : H ≠ 0 := fun h' => hh (congrArg Subtype.val h')
  have hz : e H = 0 := ρ.injective (((he H).unique h₀).trans (map_zero ρ).symm)
  exact uniform_at_point e H hn hz (fun D hd hD => point_vanish hd (ht e he D hd hD)) he

end Septic.QuarticMotion
