import Septic.QuarticMotionBigMap
import Septic.QuarticMotionBlockOperators
import Septic.MotionsNormalize

/-! Записка 62. §§6,8. Перенос проекций через вложение полей и аффинную нормировку. -/
namespace Septic.QuarticMotion
open Equiv Finset Module
open scoped Classical
variable {M : Type} [Field M] {q y : Label → M} {i j : Label}
variable {k : Type} [Field k] [Algebra k M]

open Motions
variable {N : Type} [Field N] [Algebra k N]

theorem average_map (f : M →ₐ[k] N) (q z : Label → M) (l : Label) :
    means (f ∘ q) (f ∘ z) (block (f ∘ q) l) = f (means q z (block q l)) := by
  have he : members (f ∘ q) (block (f ∘ q) l) = members q (block q l) := by
    ext a
    simp [members,block]
    exact f.injective.eq_iff
  simp [means,he]

theorem outer_map (f : M →ₐ[k] N) (q z : Label → M) :
    outerPart (f ∘ q) (f ∘ z) = f ∘ outerPart q z := by
  funext l
  simp only [Function.comp_apply,outer_value,average_map,map_sub]

theorem inner_map (f : M →ₐ[k] N) (q z : Label → M) :
    innerPart (f ∘ q) (f ∘ z) = f ∘ innerPart q z := by
  funext l
  simp only [Function.comp_apply,inner_value,average_map,map_sub]

theorem big_normalized {π : (Label → M) →ₗ[M] (Label → M)} (hp : π 1 = 0)
    (hy : y 1 ≠ y 0) (h : Big k (π y)) : Big k (π (normed y 0 1)) := by
  have he : normed y 0 1 = (y 1 - y 0)⁻¹ • (y - y 0 • (1 : Label → M)) := by
    funext l
    simp [normed,div_eq_inv_mul]
  rw [he,map_smul,map_sub,map_smul,hp,smul_zero,sub_zero]
  exact h.scale (inv_ne_zero (sub_ne_zero.mpr hy))

variable [CharZero M] [CharZero N]

theorem big_blocks_iff (f : M →ₐ[k] N) (q z : Label → M) :
    (Big k (outerPart (f ∘ q) (f ∘ z)) ∧ Big k (innerPart (f ∘ q) (f ∘ z))) ↔
      Big k (outerPart q z) ∧ Big k (innerPart q z) := by
  rw [outer_map,inner_map]
  exact ⟨fun h => ⟨Big.of_map f h.1,Big.of_map f h.2⟩,
    fun h => ⟨h.1.map f,h.2.map f⟩⟩

end Septic.QuarticMotion
