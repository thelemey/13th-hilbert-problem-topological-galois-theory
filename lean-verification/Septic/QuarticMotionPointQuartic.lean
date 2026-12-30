import Septic.QuarticMotionPointEquations
import Septic.QuarticMotionQuotient

/-! Записка 62. §8. Касательные векторы с неподвижным центрированным выходом. -/
namespace Septic.QuarticMotion
open scoped Classical
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {e : A →ₐ[K] K} {D : A →ₗ[K] K} {h : A}
open Finset
variable {X : Label → A}

open Polynomial

def expression (p : Fin 3 → A) (x : A) := x^4 + p 0*x^3 + p 1*x^2 + p 2*x

theorem AtPoint.expression_diff (hd : AtPoint e D) (p : Fin 3 → A) (x : A) :
    D (expression p x) =
      eval (e x) (derivative (quartic (e (p 0)) (e (p 1)) (e (p 2)))) * D x +
        cubic (D ∘ p) (e x) := by
  simp only [expression,map_add,hd _ _,hd.power,map_pow,quartic_derivative,cubic,
    Function.comp_apply]
  norm_num
  ring

theorem AtPoint.rigid [CharZero K] (hd : AtPoint e D) {p : Fin 3 → A} {z : K}
    (hp : ∏ i, X i = -1) (hs : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∑ i, X i ^ j = 0)
    (hc : (univ.image (e ∘ X)).card = 4)
    (he : quartic (e (p 0)) (e (p 1)) (e (p 2)) = factor (e ∘ X) - C z)
    (hv : ∀ l, D (expression p (X l) - expression p (X 0)) = 0) :
    (∀ i, D (X i) = 0) ∧ ∀ l, D (p l) = 0 := by
  let d : Tangent (e ∘ X) := ⟨D ∘ X,tangent_iff.mpr (hd.blocks hp hs hc)⟩
  have hh (i : Label) : variations (e ∘ X) (quartic (e (p 0)) (e (p 1)) (e (p 2)))
      (d,D ∘ p,0) i = D (expression p (X 0)) := by
    rw [variations_value,add_zero]
    have hi := hv i
    rw [map_sub,sub_eq_zero,hd.expression_diff] at hi
    exact hi
  obtain ⟨hx,hu,_⟩ := variation_eq_constant he hc hh
  exact ⟨fun i => congrFun (congrArg Subtype.val hx) i,fun l => congrFun hu l⟩

end Septic.QuarticMotion
