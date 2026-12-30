import Septic.QuarticMotionLimitsOverBase

/-! Записка 62. §8. Перенос предельного многочлена в поле нормированных отношений. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
variable {U W Z : M} {p : Fin 3 → k} {i j : Label}


open Polynomial
variable {K : Type} [Field K]

theorem quartic_polynomial_map (f : k →+* K) (l m n : k) :
    (quartic l m n).map f = quartic (f l) (f m) (f n) := by
  simp [quartic,poly]

theorem Limits.lift_equation (h : Limits r X U W Z t p) (ι : k →+* K)
    (ρ : K →+* Resid V) (he : ∀ a, ρ (ι a) = r a) :
    ∃ z : K, quartic (ι (p 0)) (ι (p 1)) (ι (p 2)) = factor (ι ∘ t) - C z := by
  refine ⟨∏ a ∈ univ.image (ι ∘ t), a,?_⟩
  apply Polynomial.map_injective ρ ρ.injective
  have hh : ρ ∘ (ι ∘ t) = r ∘ t := funext (fun l => he (t l))
  have hp : ρ (∏ a ∈ univ.image (ι ∘ t), a) = ∏ a ∈ univ.image (r ∘ t), a := by
    rw [← hh,map_prod]
    symm
    rw [← image_image,prod_image ρ.injective.injOn]
  rw [quartic_polynomial_map,Polynomial.map_sub,← factor_map,map_C,hh,hp,he,he,he]
  exact h.equation

end Septic.QuarticMotion
