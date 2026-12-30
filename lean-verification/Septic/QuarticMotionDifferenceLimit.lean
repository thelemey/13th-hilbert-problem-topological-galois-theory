import Septic.QuarticMotionOutputParameter
import Septic.QuarticMotionOutputJet

/-! Записка 62. §8. Центрированный выход как элемент алгебры координат. -/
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

theorem difference_values (X : Label → M) (U W Z : M) (i : Label) :
    outputDifference X ![U,W,Z] i =
      values X (quartic U W Z) i - values X (quartic U W Z) 0 := by
  simp [outputDifference,expression,values,quartic_eval]

omit [Algebra k M] in
theorem reduce_expression {x : M} {a : k} (hx : Reduces V x (r a))
    (hc : ∀ i, Reduces V (![U,W,Z] i) (r (p i))) :
    Reduces V (expression ![U,W,Z] x) (r (eval a (quartic (p 0) (p 1) (p 2)))) := by
  rw [quartic_eval,map_add,map_add,map_add,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow]
  exact (((hx.pow 4).add ((hc 0).mul (hx.pow 3))).add ((hc 1).mul (hx.pow 2))).add
    ((hc 2).mul hx)

theorem Limits.output_zero (h : Limits r X U W Z t p) (i : Label) :
    Reduces V (outputDifference X ![U,W,Z] i) 0 := by
  have hh := (reduce_expression (h.inputs i) h.coeffs).sub
    (reduce_expression (h.inputs 0) h.coeffs)
  rw [h.common i,sub_self] at hh
  exact hh

theorem hamilton_powers (hh : Hamilton X) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∑ i, X i ^ j = 0 := by
  intro j hj hj'
  have he : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases he with rfl|rfl|rfl
  · simpa only [pow_one] using hh.1
  · exact hh.2.1
  exact hh.2.2

end Septic.QuarticMotion
