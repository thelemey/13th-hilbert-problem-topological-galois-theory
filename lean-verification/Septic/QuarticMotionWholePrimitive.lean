import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.PrimitiveElement

/-! Записка 62. §9. Целый элемент, различающий все вложения. -/
namespace Septic.QuarticMotion
open Function
open scoped Classical
variable {R L M Ω : Type} [CommRing R] [IsDomain R]
    [Field L] [Field M] [Field Ω] [Algebra R L] [IsFractionRing R L]
    [Algebra R M] [Algebra L M] [IsScalarTower R L M]
    [Algebra R Ω] [Algebra L Ω] [IsScalarTower R L Ω]
    [FiniteDimensional L M] [Algebra.IsSeparable L M] [IsAlgClosed Ω]

theorem whole_primitive :
    ∃ x : integralClosure R M, Injective (fun φ : M →ₐ[L] Ω => φ x.val) := by
  obtain ⟨u,hu⟩ := Field.exists_primitive_element L M
  have he := (Field.primitive_element_iff_algHom_eq_of_eval' L Ω
    (fun _ => IsAlgClosed.splits_codomain _) u).mp hu
  haveI : Algebra.IsAlgebraic R M := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstanceAs (Algebra.IsAlgebraic L M))
  obtain ⟨r,hr,hi⟩ := (Algebra.IsAlgebraic.isAlgebraic (R:=R) u).exists_integral_multiple
  refine ⟨⟨r • u,hi⟩,fun φ ψ h => he ?_⟩
  have hn : algebraMap R Ω r ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R L Ω]
    rw [map_ne_zero,ne_eq,IsFractionRing.to_map_eq_zero_iff]
    exact hr
  change (φ.restrictScalars R) (r • u) = (ψ.restrictScalars R) (r • u) at h
  rw [map_smul,map_smul,Algebra.smul_def,Algebra.smul_def] at h
  exact mul_left_cancel₀ hn h

noncomputable def wholeMap (R : Type) [CommRing R] [Algebra R M] [Algebra R L]
    [Algebra R Ω] [IsScalarTower R L M] [IsScalarTower R L Ω] (φ : M →ₐ[L] Ω) :
    integralClosure R M →ₐ[R] integralClosure R Ω :=
  ((φ.restrictScalars R).comp (integralClosure R M).val).codRestrict (integralClosure R Ω)
    fun x => x.property.map (φ.restrictScalars R)

end Septic.QuarticMotion
