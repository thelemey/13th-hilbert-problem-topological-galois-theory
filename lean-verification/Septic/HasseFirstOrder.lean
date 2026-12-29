import Septic.HasseJacobian
import Septic.HasseSmooth

/-! Записка 55. §2. Отождествление матрицы Якоби с производной уравнения на коэффициенты вдоль каждой прямой. -/
namespace Septic.HasseWitt
open Finset Polynomial Module
open scoped Classical
variable {k : Type} [Field k] {u : Label → k} {a b : k} {p : k[X]}
    {i j : Label} {v : k × (Label → k)}

noncomputable def axis (a s : k) : k[X] := C a + C s * X

noncomputable def movingProduct (u : Label → k) (v : Label → k) (b : k) : k[X] :=
  ∏ i, (C b - axis (u i) (v i))

noncomputable def direction (a : k) : k[X] := X^3+X^2+C (6*a^5)*X

noncomputable def verticalTop (b : k) : k[X] :=
  C (b^7) + X^3 * C (b^3) + X^4 * C (b^2) + C b + X^7

theorem direction_eval (a b : k) : (direction a).eval b = ft a b := by
  simp only [direction,ft,eval_add,eval_mul,eval_C,eval_X,eval_pow]

theorem product_speed (u v : Label → k) (b : k) :
    (derivative (movingProduct u v b)).eval 0 =
      -∑ i, v i * (deleted u i).eval b := by
  let f (i : Label) := C b - axis (u i) (v i)
  have he : derivative (movingProduct u v b) =
      ∑ i, (∏ j ∈ univ.erase i, f j) * derivative (f i) :=
    derivative_prod (s:=(univ : Finset Label).val) (f:=f)
  rw [he,eval_finset_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp only [f,deleted,axis,derivative_sub,derivative_add,derivative_mul,derivative_C,
    derivative_X,eval_prod,eval_mul,eval_C,eval_sub,eval_X,eval_add,eval_neg,
    zero_mul,mul_zero,add_zero,zero_add,mul_one,zero_sub,mul_neg]
  rw [mul_comm]

def Linearizes (P : k → k[X]) (a : k) (p : k[X]) : Prop :=
  ∀ (u : Label → k) (v : k × (Label → k)) (b : k),
    (derivative ((P b).comp (axis a v.1) - movingProduct u v.2 b)).eval 0 =
      (jacobian p u v).eval b

theorem first_order {P : k → k[X]} (hp : ∀ b, (derivative (P b)).eval a = p.eval b) :
    Linearizes P a p := by
  intro u v b
  rw [derivative_sub,derivative_comp,eval_sub,product_speed,eval_mul,eval_comp,
    jacobian_apply]
  simp only [axis,eval_add,eval_C,eval_X,eval_mul,mul_zero,add_zero,hp,derivative_add,
    derivative_C,derivative_mul,derivative_X,zero_mul,zero_add,mul_one,smul_eq_C_mul,
    eval_finset_sum,sub_neg_eq_add]

theorem first_order_finite (a : k) : Linearizes vertical a (direction a) :=
  first_order fun b => (vertical_derivative a b).trans (direction_eval a b).symm

theorem first_order_infinite : Linearizes (verticalTop (k:=k)) 0 0 := by
  apply first_order
  intro b
  simp only [verticalTop,derivative_add,derivative_C,derivative_mul,derivative_X_pow]
  norm_num

end Septic.HasseWitt
