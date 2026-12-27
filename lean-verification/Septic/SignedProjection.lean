import Septic.SignedMinor

/-! Записка 43, лемма 4. Проекция двух радикальных столбцов
по модулю любых четырёх столбцов из F. -/
namespace Septic
open Finset

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    {l : Label → Ω} {t : Label → F} {A B : Ω}
    {v : Fin 4 → Label → F} {a : Fin 4 → Ω}

theorem signed_projection (he : ∀ i, (A+B*algebraMap F Ω (t i))*l i =
      ∑ j, a j * algebraMap F Ω (v j i))
    {c : Label → F} (hc : ∀ j, ∑ i, c i*v j i = 0) :
    A*signedSum l c + B*signedSum l (fun i => t i*c i) = 0 := by
  rw [signedSum,signedSum,mul_sum,mul_sum,← sum_add_distrib]
  calc
    _ = ∑ i, ∑ j, a j * algebraMap F Ω (c i * v j i) := by
      apply sum_congr rfl
      intro i _
      calc
        _ = algebraMap F Ω (c i) * ((A+B*algebraMap F Ω (t i))*l i) := by
          rw [map_mul]
          ring
        _ = _ := by
          rw [he,mul_sum]
          apply sum_congr rfl
          intro j _
          rw [map_mul,mul_left_comm]
    _ = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro j _
      rw [← mul_sum,← map_sum,hc,map_zero,mul_zero]

theorem signed_eliminate [CharZero Ω] (h : SeparateSigns F l) (hi : Function.Injective t)
    (he : ∀ i, (A+B*algebraMap F Ω (t i))*l i =
      ∑ j, a j * algebraMap F Ω (v j i)) : A = 0 ∧ B = 0 := by
  obtain ⟨c,hc,_,hc'⟩ := annihilator_four v 0
  obtain ⟨i,hi'⟩ : ∃ i, c i ≠ 0 := by
    by_contra! hh
    exact hc (funext hh)
  obtain ⟨d,hd,hd',hd''⟩ := annihilator_four v i
  have hn := sub_ne_zero.mpr (signed_minor h hi hi' hd' hd)
  have hc₁ := signed_projection he hc'
  have hd₁ := signed_projection he hd''
  constructor
  · apply (mul_eq_zero.mp _).resolve_right hn
    linear_combination (signedSum l (fun j => t j*d j)) * hc₁ -
      (signedSum l (fun j => t j*c j)) * hd₁
  · apply (mul_eq_zero.mp _).resolve_right hn
    linear_combination signedSum l c * hd₁ - signedSum l d * hc₁

end Septic
