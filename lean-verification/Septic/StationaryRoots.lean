import Septic.ControlDirections
import Septic.SampleDirections
import Septic.RootLabels

/-! Записка 49, предложение 3. Любые три различных корня
определяют направление изменения всех трёх коэффициентов. -/
namespace Septic.Control
open Diagram Diagram.Sample
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M}

theorem stationary_roots (hd : Directions d a b c T) (hi : Function.Injective x)
    (hx : ∀ i, f a b c (x i) = 0) {w : Row M}
    (h : ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ pairing w (gradientRow d (x i)) = 0 ∧
      pairing w (gradientRow d (x j)) = 0 ∧ pairing w (gradientRow d (x l)) = 0) : w = 0 := by
  let D := direction d w
  have he (i) (hz : pairing w (gradientRow d (x i)) = 0) :
      D c + D b * x i + D a * (x i)^2 = 0 := by
    have hu : D (x i) = 0 := (direction_apply _ _ _).trans hz
    have hh := congrArg D (hx i)
    simp only [f,map_add,D.leibniz,D.leibniz_pow,D.map_one_eq_zero,map_zero,
      smul_eq_mul,nsmul_eq_mul,hu] at hh
    apply (mul_eq_zero.mp _).resolve_left (root_ne_zero (hx i))
    linear_combination hh
  obtain ⟨i,j,l,hij,hil,hjl,h₁,h₂,h₃⟩ := h
  have hf (n) (hn : i ≠ n) (hz : pairing w (gradientRow d (x n)) = 0) :
      D b + D a * (x i + x n) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr (hi.ne hn))
    linear_combination he i h₁ - he n hz
  have ha : D a = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr (hi.ne hjl))
    linear_combination hf j hij h₂ - hf l hil h₃
  have hb : D b = 0 := by simpa [ha] using hf j hij h₂
  have hc : D c = 0 := by simpa [ha,hb] using he i h₁
  have hw (n : Fin 3) : D (![a,b,c] n) = w n := by
    rw [direction_apply]
    simp only [pairing,gradientRow,hd.normalized]
    fin_cases n <;> simp
  funext n
  rw [← hw]
  fin_cases n
  · exact ha
  · exact hb
  · exact hc

end Septic.Control
