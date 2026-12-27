import Septic.MovingFraction
import Septic.RatioClasses
import Septic.SignedProjection

/-! Записка 43, §7. После извлечения квадратных корней
иррациональная часть скоростей лежит в двух столбцах l и tl. -/
namespace Septic
open Finset

variable {F k Ω : Type} [Field F] [Field k] [Field Ω] [Algebra F Ω] [Algebra k Ω]

theorem IndependentSquares.paired {a b : Label → F} (h : IndependentSquares (Sum.elim a b)) :
    IndependentSquares (fun i => a i * b i) := by
  intro s hs
  have he := h (s.disjSum s) (by obtain ⟨i,hi⟩ := hs; exact ⟨Sum.inl i,by simp [hi]⟩)
  rw [prod_sumElim] at he
  rwa [prod_mul_distrib]

theorem moving_sqrt_linear {w p q t : Ω} (hw : w^2 = moving p q t) (hq : t - q ≠ 0) :
    (w*(t-q))^2 = (t-p)*(t-q) := by
  rw [mul_pow,hw,moving,pow_two,← mul_assoc,div_mul_cancel₀ _ hq]

theorem root_equation {w p q t : Ω} (hw : w^2 = moving p q t) (hq : t - q ≠ 0)
    (d : Derivation k Ω Ω) {A B C : Ω} (h : d w = A+B*w+C*w^2) :
    ((-2*q*A - 2*p*C) + (2*A+2*C)*t)*(w*(t-q)) =
      (p-q)*d t + (q*d p - p*d q - 2*B*p*q) +
      (d q-d p+2*B*(p+q))*t + (-2*B)*t^2 := by
  have hf := congrArg d hw
  rw [pow_two,d.leibniz,smul_eq_mul,h,moving_derivative,eq_div_iff (pow_ne_zero _ hq)] at hf
  have ht := (eq_div_iff hq).mp hw
  linear_combination hf - (2*B*(t-q)+2*C*w*(t-q))*ht

theorem signs_of_root [IsAlgClosed Ω] [CharZero F] [Algebra.IsAlgebraic F Ω]
    {l : Label → Ω} {a : Label → F} (h : IndependentSquares a)
    (hl : ∀ i, l i ^ 2 = algebraMap F Ω (a i)) : SeparateSigns F l := by
  refine ⟨?_,radical_sign h hl⟩
  intro i hi
  have he := hl i
  rw [hi,zero_pow (by decide : 2 ≠ 0)] at he
  exact (map_ne_zero _).mpr (h.ne i) he.symm

end Septic
