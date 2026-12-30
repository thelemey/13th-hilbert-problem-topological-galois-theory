import Septic.NinetyRecoverNormal
import Septic.NinetyRegularInside

/-! Записка 52. §8. Сохранение степени поля меток над промежуточным подполем регулярного расширения. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
open Descent Price.Scalar
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K Y F : IntermediateField k Ω}

variable {D M N : Type} [Field D] [Field M] [Field N] [Algebra D M]
    [Algebra D Ω] [Algebra M Ω] [IsScalarTower D M Ω] [Algebra D N]

theorem regular_between (h : algebraicClosure D M = ⊥) (F : IntermediateField k Ω)
    [Algebra D F] [IsScalarTower D F Ω]
    (hout : ∀ a ∈ F, ∃ b : M, algebraMap M Ω b = a) : algebraicClosure D F = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro x hx
  obtain ⟨b,hb⟩ := hout x.val x.property
  have ha : IsAlgebraic D (algebraMap M Ω b) := by
    rw [hb]
    exact (isAlgebraic_algebraMap_iff (R:=D) (algebraMap F Ω).injective).mpr
      (mem_algebraicClosure_iff.mp hx)
  have hc : b ∈ algebraicClosure D M := mem_algebraicClosure_iff.mpr
    ((isAlgebraic_algebraMap_iff (R:=D) (algebraMap M Ω).injective).mp ha)
  rw [h] at hc
  obtain ⟨a,rfl⟩ := mem_bot.mp hc
  refine mem_bot.mpr ⟨a,(algebraMap F Ω).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply D F Ω,IsScalarTower.algebraMap_apply D M Ω,hb]
  rfl

theorem section_dvd [CharZero D] [FiniteDimensional D N]
    (h : algebraicClosure D M = ⊥) (hin : ∀ a : D, algebraMap D Ω a ∈ F)
    (hout : ∀ a ∈ F, ∃ b : M, algebraMap M Ω b = a)
    (j : N →ₐ[D] Ω) {w : Label → N} (hw : adjoin D (Set.range w) = ⊤)
    (hy : ∀ a, j (w a) ∈ Y) :
    finrank D N ∣ extensionDegree F Y := by
  letI : Algebra D F := ((algebraMap D Ω).codRestrict F hin).toAlgebra
  letI : IsScalarTower D F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hr := regular_between h F hout
  obtain ⟨z,hz⟩ := Field.exists_primitive_element D N
  obtain ⟨_,hd,_⟩ := regular_primitive hr j hz
  have hmem : j z ∈ F ⊔ Y := by
    refine generated_mem j.toRingHom (F ⊔ Y) hw ?_ ?_ z
    · intro a
      change j (algebraMap D N a) ∈ F ⊔ Y
      rw [j.commutes]
      exact (show F ≤ F ⊔ Y from le_sup_left) (hin a)
    · rintro _ ⟨a,rfl⟩
      exact (show Y ≤ F ⊔ Y from le_sup_right) (hy a)
  have hm := degree_mul (le_enlarge F (j z)) (enlarge_le le_sup_left hmem)
  rw [degree_sup,degree_restrict,hd] at hm
  exact ⟨_,hm.symm⟩

end Septic.Ninety
