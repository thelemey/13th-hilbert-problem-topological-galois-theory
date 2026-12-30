import Septic.QuarticMotionBlockPlane
import Septic.QuarticMotionBlockSymmetry

/-! Записка 62. §6. Две проекции, совместимые с транспозицией внутри нетривиального блока. -/
namespace Septic.QuarticMotion
open Equiv Finset Module
open scoped Classical
variable {M : Type} [Field M] {q y : Label → M} {i j : Label}
variable {k : Type} [Field k] [Algebra k M]

omit [Field M] in
theorem some_collision (hc : (univ.image q).card = 4) :
    ∃ i j, i ≠ j ∧ q i = q j := by
  by_contra! h
  have hi : Function.Injective q := fun i j he => by
    by_contra hn
    exact h i j hn he
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hc
  contradiction

theorem inner_value (q y : Label → M) (l : Label) :
    innerPart q y l = y l - means q y (block q l) := rfl

omit [Field M] in
theorem block_swap (h : q i = q j) (l : Label) : block q (swap i j l) = block q l :=
  Subtype.ext (swap_preserves h l)

theorem inner_swap (h : q i = q j) (z : Label → M) :
    innerPart q (z ∘ swap i j) = innerPart q z ∘ swap i j := by
  funext l
  simp only [Function.comp_apply,inner_value,average_swap h,block_swap h]

theorem outer_swap (h : q i = q j) (z : Label → M) :
    outerPart q (z ∘ swap i j) = outerPart q z ∘ swap i j := by
  funext l
  simp only [Function.comp_apply,outer_value,average_swap h,block_swap h]

theorem inner_action (q : Label → M) (φ : M ≃ₐ[k] M) (z : Label → M) :
    innerPart q (φ ∘ z) = φ ∘ innerPart q z := by
  funext l
  simp only [Function.comp_apply,inner_value,average_action,map_sub]

theorem outer_action (q : Label → M) (φ : M ≃ₐ[k] M) (z : Label → M) :
    outerPart q (φ ∘ z) = φ ∘ outerPart q z := by
  funext l
  simp only [Function.comp_apply,outer_value,average_action,map_sub]

variable [CharZero M]

theorem inner_deriv (q : Label → M) (D : Derivation k M M) (z : Label → M) :
    innerPart q (D ∘ z) = D ∘ innerPart q z := by
  funext l
  simp only [Function.comp_apply,inner_value,average_deriv,map_sub]

theorem outer_deriv (q : Label → M) (D : Derivation k M M) (z : Label → M) :
    outerPart q (D ∘ z) = D ∘ outerPart q z := by
  funext l
  simp only [Function.comp_apply,outer_value,average_deriv,map_sub]

theorem inner_one (q : Label → M) : innerPart q 1 = 0 := inner_repeat q 1

theorem outer_one (q : Label → M) : outerPart q 1 = 0 := by
  funext l
  rw [outer_value,average_one]
  exact sub_self _

end Septic.QuarticMotion
