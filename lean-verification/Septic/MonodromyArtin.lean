import Septic.ThresholdSum
import Septic.RestrictGalois

/-! Записка 53. Точность действия после перехода к неподвижному полю коммутирующей конечной группы. -/
namespace Septic.Monodromy
open IntermediateField
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {Γ : Type} [Group Γ] [Finite Γ] {C : IntermediateField k X}
    (ρ : A7 →* (X ≃ₐ[k] X)) (σ : Γ →* (X ≃ₐ[k] X))

theorem in_action (H : Subgroup (X ≃ₐ[k] X)) [Finite H] (τ : X ≃ₐ[k] X)
    (ht : ∀ a ∈ fixedField H, τ a = a) : τ ∈ H := by
  let F := FixedPoints.subfield H X
  let t : X ≃ₐ[F] X := AlgEquiv.ofRingEquiv (f:=τ.toRingEquiv)
    (fun a => ht a.val a.property)
  obtain ⟨s,hs⟩ := FixedPoints.toAlgAut_surjective H X t
  have he : s.val = τ := AlgEquiv.ext (fun a => DFunLike.congr_fun hs a)
  exact he ▸ s.property

theorem faithful_on_fixed (hi : Function.Injective ρ)
    (hc : ∀ g r x, ρ g (σ r x) = σ r (ρ g x)) (g : A7)
    (hg : ∀ a ∈ fixedField σ.range, ρ g a = a) : g = 1 := by
  letI : Finite σ.range := Finite.of_surjective σ.rangeRestrict σ.rangeRestrict_surjective
  obtain ⟨r,hr⟩ := in_action σ.range (ρ g) hg
  have hn : g ∈ Subgroup.center A7 := by
    refine Subgroup.mem_center_iff.mpr fun t => hi ?_
    rw [map_mul,map_mul,← hr]
    exact AlgEquiv.ext (hc t r)
  rw [alternatingGroup.center_eq_bot (by simp [Label]),Subgroup.mem_bot] at hn
  exact hn

theorem fixed_curve (h : CurveField k X) : CurveField k (fixedField σ.range) := by
  letI : Finite σ.range := Finite.of_surjective σ.rangeRestrict σ.rangeRestrict_surjective
  letI : FiniteDimensional (fixedField σ.range) X :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield σ.range X) X)
  exact Threshold.base_curve h

end Septic.Monodromy
