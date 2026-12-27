import Septic.ProfileAtPlace
import Septic.DifferentialOrder

/-! Записка 46, лемма 4. Дифференцируем уравнение графика.
Изменение матрицы даёт в координате X многочлен степени
не выше двух. После умножения на X он исчезает в сумме. -/
namespace Septic
open Finset
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {a b c d t x : M} (δ : Derivation F M M)

theorem graph_velocity (he : (c*t+d)*x = a*t+b) :
    (a*d-b*c)*δ x =
    (a-c*x)^2*δ t + (d*x-b)*(δ a-x*δ c) + (a-c*x)*(δ b-x*δ d) := by
  have hh := congrArg δ he
  simp only [map_add,δ.leibniz,smul_eq_mul] at hh
  linear_combination (a-c*x)*hh + (c*δ x - δ a + x*δ c)*he

variable {A X : Label → M} [CharZero M]

theorem Hamilton.sum_velocity (hx : Hamilton X) : ∑ i, X i * δ (X i) = 0 := by
  have he := congrArg δ hx.2.1
  simp only [sq,map_sum,δ.leibniz,smul_eq_mul,sum_add_distrib,map_zero] at he
  exact (mul_eq_zero.mp ((two_mul _).trans he)).resolve_left two_ne_zero

theorem Hamilton.tangent (hx : Hamilton X) (he : GraphEq A X a b c d) :
    ∑ i, X i * (a-c*X i)^2 * δ (A i) = 0 := by
  let U := -b*δ a+a*δ b
  let V := d*δ a+b*δ c-a*δ d-c*δ b
  let W := -d*δ c+c*δ d
  have hh (i : Label) : X i * (a-c*X i)^2 * δ (A i) =
      (a*d-b*c)*(X i*δ (X i)) - U*X i - V*X i^2 - W*X i^3 := by
    unfold U V W
    linear_combination -(X i)*graph_velocity δ (he i)
  rw [sum_congr rfl fun i _ => hh i]
  simp only [sum_sub_distrib,← mul_sum,hx.sum_velocity δ,hx.1,hx.2.1,hx.2.2,mul_zero,
    sub_zero]

end Septic
