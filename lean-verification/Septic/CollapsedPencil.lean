import Septic.PencilBracket

/-! Записка 44, §5. При нулевом дискриминанте симметрической части
минора пучок даёт прежние двойные отношения. Сокращаем только
множители, ненулевые на всех семи метках. -/
namespace Septic
variable {M : Type} [Field M] {x t : Label → M} {A B C : M}

theorem scaled_cross {f : Label → M} {r : M} (hf : ∀ i, f i ≠ 0) (hr : r ≠ 0)
    (h : ∀ i j, f i*f j*(x i-x j) = r*(t i-t j)) :
    normalized x = normalized t := by
  funext i
  have he := cross_of_bracket (p := x) (q := fun _ => 1) (y := t) hf hr
    (by intro a b; simpa [bracket] using h a b) i 0 1 2
  simpa [crossHom,bracket,normalized,cross] using he

theorem Pencil.collapsed (h : Pencil x t A B C) (ht : Function.Injective t)
    (hz : B^2-A*C = 0) : normalized x = normalized t := by
  have hu := h.nonzero ht
  obtain ⟨w,hn,he⟩ := h
  by_cases ha : A = 0
  · subst A
    have hb : B = 0 := by simpa using hz
    subst B
    have hc : C ≠ 0 := by simpa using hu
    apply scaled_cross (f := fun i => C/w i) (fun i => div_ne_zero hc (hn i)) hc
    intro i j
    rw [div_mul_div_comm,div_mul_eq_mul_div,div_eq_iff (mul_ne_zero (hn i) (hn j))]
    have hh := he i j
    simp only [minorValue,zero_mul,zero_add] at hh
    linear_combination -C*hh
  have hh (i j) :
      (A*x i+B)*(A*x j+B)*(x i-x j) = A*(t i-t j)*(w i*w j) := by
    have hg := he i j
    unfold minorValue at hg
    linear_combination (x i-x j)*hz - A*hg
  have hm (i) : A*x i+B ≠ 0 := by
    obtain ⟨j,hj⟩ := exists_ne i
    intro hp
    have hn' := hh i j
    rw [hp,zero_mul,zero_mul] at hn'
    exact mul_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr (ht.ne hj.symm)))
      (mul_ne_zero (hn i) (hn j)) hn'.symm
  apply scaled_cross (f := fun i => (A*x i+B)/w i) (fun i => div_ne_zero (hm i) (hn i)) ha
  intro i j
  rw [div_mul_div_comm,div_mul_eq_mul_div,div_eq_iff (mul_ne_zero (hn i) (hn j))]
  exact hh i j

end Septic
