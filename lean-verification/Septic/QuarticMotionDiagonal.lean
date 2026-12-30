import Septic.QuarticMotionSplitting
import Septic.QuarticMotionRepeated

/-! Записка 62. §5. Обратимость диагональной части в касательном пространстве входов. -/
namespace Septic.QuarticMotion
open Finset Module
open scoped Classical
variable {M : Type} [Field M] {q y d : Label → M} {i j : Label}
open Polynomial
variable {U W Z : M} {f : M → M} {p : Fin 3 → M}

variable [CharZero M]

noncomputable abbrev Tangent (q : Label → M) := LinearMap.ker (means q)

theorem tangent_iff : d ∈ Tangent q ↔ BlockSums q d := LinearMap.mem_ker.trans zero_means

noncomputable def diagonal (q : Label → M) (f : M → M) : Tangent q →ₗ[M] Tangent q where
  toFun d := ⟨fun i => d.val i * f (q i),tangent_iff.mpr ((tangent_iff.mp d.property).multiply f)⟩
  map_add' x y := by ext i;exact add_mul _ _ _
  map_smul' a x := by ext i;exact mul_assoc _ _ _

theorem diagonal_bijective (hn : ∀ i, f (q i) ≠ 0) : Function.Bijective (diagonal q f) := by
  have hi : Function.Injective (diagonal q f) := by
    intro x y he
    apply Subtype.ext
    funext i
    exact mul_right_cancel₀ (hn i) (congrFun (congrArg Subtype.val he) i)
  exact ⟨hi,(LinearMap.injective_iff_surjective).mp hi⟩

omit [CharZero M] in
theorem slope_ne {P : M[X]} (he : P = factor q - C U) (i : Label) :
    eval (q i) (derivative P) ≠ 0 := by
  rw [he,derivative_sub,derivative_C,sub_zero]
  exact factor_simple q i

theorem slope_bijective {P : M[X]} (he : P = factor q - C U) :
    Function.Bijective (diagonal q (fun z => eval z (derivative P))) :=
  diagonal_bijective (slope_ne he)

end Septic.QuarticMotion
