import Septic.ThresholdGap

/-! Записка 53. Переход от произвольного точного действия к расширению Галуа над неподвижным полем. -/
namespace Septic.Threshold
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : IntermediateField k M}
    {v : Valuation D ℤᵐ⁰} {w : Place k M}

variable [CharZero k] [CharZero M] [IsAlgClosed k]

theorem faithful (h : CurveField k M) (ρ : A7 →* (M ≃ₐ[k] M))
    (hi : Function.Injective ρ) :
    gapGenus k (fixedField ρ.range) + 136 ≤ gapGenus k M := by
  let H := ρ.range
  letI : Finite H := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  letI : FiniteDimensional (fixedField H) M :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield H M) M)
  letI : IsGalois (fixedField H) M := IsGalois.of_fixed_field M H
  let π : A7 ≃* Aut (fixedField H) :=
    (MonoidHom.ofInjective hi).trans (FixedPoints.toAlgAutMulEquiv H M)
  exact genus_gap π h

theorem over {J : Type} [Field J] [Algebra k J] [Algebra J M] [IsScalarTower k J M]
    (h : CurveField k M) (π : A7 ≃* (M ≃ₐ[J] M)) : 136 ≤ gapGenus k M := by
  let ρ : A7 →* (M ≃ₐ[k] M) :=
    { toFun := fun g => (π g).restrictScalars k
      map_one' := by rw [map_one];rfl
      map_mul' := by intro g r;rw [map_mul];rfl }
  have hi : Function.Injective ρ := by
    intro g r he
    apply π.injective
    exact AlgEquiv.ext (fun u => DFunLike.congr_fun he u)
  exact le_trans (Nat.le_add_left _ _) (faithful h ρ hi)

end Septic.Threshold
