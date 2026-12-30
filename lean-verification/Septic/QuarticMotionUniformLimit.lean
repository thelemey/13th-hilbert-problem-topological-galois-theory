import Septic.QuarticMotionOutputUniform
import Septic.QuarticMotionDifferenceLimit
import Septic.QuarticMotionLiftEquation

/-! Записка 62. §8. Униформизатор для места столкновения из §3. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
variable {U W Z : M} {p : Fin 3 → k} {i j : Label}
open Polynomial Motions
variable {b' : Fin 3 → Resid V} {A B Z' : M} {D : Derivation k M M}
    {ρ : constants D →+* Resid V}
open IntermediateField
variable {F : IntermediateField k M} {σ : F →+* Resid V}

variable [CharZero M]

set_option maxHeartbeats 800000 in
theorem Limits.uniform (h : Limits (σ.comp (algebraMap k F)) X U W Z t p)
    (hx : RootLabels A B Z' X) (hσ : ∀ a : F, Reduces V (a : M) (σ a))
    (hy : values X (quartic U W Z) 1 ≠ values X (quartic U W Z) 0)
    (hf : ∀ l, normed (values X (quartic U W Z)) 0 1 l ∈ F) :
    Uniform σ (outputDifference X ![U,W,Z] 1) (adjoin F (coordinateSet X ![U,W,Z])) := by
  letI : DecidableEq F := fun _ _ => Classical.propDecidable _
  let ι := algebraMap k F
  have hc : (univ.image (ι ∘ t)).card = 4 := by
    have hh := h.four
    change (univ.image (σ ∘ (ι ∘ t))).card = 4 at hh
    rwa [← image_image,card_image_of_injective _ σ.injective] at hh
  obtain ⟨z,he⟩ := h.lift_equation ι σ (fun _ => rfl)
  have hn := sub_ne_zero.mpr hy
  have hh : outputDifference X ![U,W,Z] 1 ≠ 0 := by rw [difference_values];exact hn
  refine output_uniform (ρ:=σ) (X:=X) (p:=![U,W,Z]) (t:=ι ∘ t) (b':=ι ∘ p) hσ h.inputs h.coeffs (input_product hx)
    (hamilton_powers (septic_hamilton hx)) hc he ?_ hh (h.output_zero 1)
  intro i
  refine ⟨⟨_,hf i⟩,?_⟩
  rw [difference_values,difference_values]
  exact (div_mul_cancel₀ _ hn).symm

end Septic.QuarticMotion
