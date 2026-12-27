import Septic.TensorCoefficients
import Mathlib.Algebra.Polynomial.Basis

/-! Записка 44, §9. Умножение на степени трансцендентного элемента
не оставляет ненулевой элемент в конечномерном пространстве. -/
namespace Septic
open Polynomial
variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem powers_escape {x a : L} (hx : Transcendental F x) (ha : a ≠ 0)
    (S : Submodule F L) [Module.Finite F S] (h : ∀ n : ℕ, x^n*a ∈ S) : False := by
  let f := (LinearMap.mulRight F a).comp (aeval x : F[X] →ₐ[F] L).toLinearMap
  have hf : Function.Injective f := fun _ _ he =>
    transcendental_iff_injective.mp hx (mul_right_cancel₀ ha he)
  have hl := (basisMonomials F).linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf)
  have he : f ∘ (basisMonomials F : ℕ → F[X]) = fun n : ℕ => x^n*a := by
    funext n
    simp only [Function.comp_apply,coe_basisMonomials,← X_pow_eq_monomial]
    change aeval x (X^n)*a = _
    rw [map_pow,aeval_X]
  rw [he] at hl
  have hh : LinearIndependent F (fun n : ℕ => (⟨x^n*a,h n⟩ : S)) :=
    LinearIndependent.of_comp S.subtype hl
  letI := hh.finite
  exact _root_.not_finite ℕ

end Septic
