import Septic.PencilBracket

/-! Записка 44, §5. Два квадрата линейных форм в невырожденном
пучке. Пока разрешены нуль знаменателя в отмеченной точке и
бесконечное значение ветвления. -/
namespace Septic
variable {M : Type} [Field M] {x t : Label → M} {a b c d e f : M}

def BranchSquares (x t : Label → M) : Prop :=
  ∃ (u v w z a b c d : M) (l : Label → M), u*z-v*w ≠ 0 ∧ (∀ i, l i ≠ 0) ∧
    (∀ i, (u*x i+v)^2 = l i*(a*t i+b)) ∧ ∀ i, (w*x i+z)^2 = l i*(c*t i+d)

theorem square_in_pencil {A B C r X Y L : M}
    (h : r^2 = B^2-A*C)
    (h₁ : L*(e*Y-b) = A*X^2-C) (h₂ : L*(-d*Y+a) = A*X+B) :
    (A*X+(B+r))^2 = L*((A*e-2*(B+r)*d)*Y+(-A*b+2*(B+r)*a)) := by
  linear_combination h - A*h₁ - 2*(B+r)*h₂

theorem branch_squares [IsAlgClosed M] [CharZero M]
    (hn : ∀ i, d*x i^2+e*x i+f ≠ 0)
    (he : ∀ i, (d*x i^2+e*x i+f)*t i = a*x i^2+b*x i+c)
    (hz : (a*f-c*d)^2-(a*e-b*d)*(b*f-c*e) ≠ 0) :
    BranchSquares x t := by
  let A := a*e-b*d
  let B := a*f-c*d
  let C := b*f-c*e
  let l (i : Label) := d*x i^2+e*x i+f
  have h₁ (i) : l i*(e*t i-b) = A*x i^2-C := by
    unfold l A C
    linear_combination e*(he i)
  have h₂ (i) : l i*(-d*t i+a) = A*x i+B := by
    unfold l A B
    linear_combination -d*(he i)
  by_cases ha : A = 0
  · have hb : B ≠ 0 := by
      change B^2-A*C ≠ 0 at hz
      simpa [ha] using hz
    have h₃ (i) : l i*(f*t i-c) = B*x i^2+C*x i := by
      unfold l B C
      linear_combination f*(he i)
    simp only [ha,zero_mul,zero_add] at h₂
    refine ⟨2*B,C,0,B,4*B*f-C^2/B*d,-4*B*c+C^2/B*a,-B*d,B*a,l,?_,hn,fun i => ?_,fun i => ?_⟩
    · rw [mul_zero,sub_zero]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hb) hb
    · have h₄ : C^2/B*B = C^2 := div_mul_cancel₀ _ hb
      linear_combination -4*B*h₃ i - C^2/B*h₂ i - h₄
    · linear_combination -B*h₂ i
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (B^2-A*C) (by decide : 0 < 2)
  have hr' : r ≠ 0 := by
    intro h
    exact hz (hr.symm.trans (by simp [h]))
  let U (s : M) := A*e-2*(B+s)*d
  let W (s : M) := -A*b+2*(B+s)*a
  refine ⟨A,B+r,A,B+(-r),U r,W r,U (-r),W (-r),l,?_,hn,fun i => ?_,fun i => ?_⟩
  · convert mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) ha) hr' using 1
    ring
  · exact square_in_pencil hr (h₁ i) (h₂ i)
  · exact square_in_pencil (by rw [neg_sq,hr]) (h₁ i) (h₂ i)

end Septic
