import Septic.HasseResultant
import Septic.HasseIrreducible
import Septic.SevenDiscriminant

/-! Записка 55. §2, (3). Произведение значений производной на семи корнях через кубический многочлен. -/
namespace Septic.HasseWitt
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {t x : F} {z : Label → F}
    (hp : sevenPolynomial z = family t)

theorem difference (hp : sevenPolynomial z = family t) (b : F) :
    (∏ i, (z i-b)) = -f t t (t^6) b := by
  have hh := congrArg (eval b) hp
  simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,family,
    septic,eval_add,eval_mul,eval_pow,eval_one] at hh
  have hu : ∏ i, (z i-b) = ∏ i, (-(b-z i)) :=
    prod_congr rfl fun _ _ => (neg_sub _ _).symm
  rw [hu,prod_neg,hh]
  norm_num [Label,f]

include hp

theorem scaled_product (he : 4*t ≠ 0) (b : F) :
    (∏ i, (4*t*z i-b)) = -scaled t b := by
  have hh (i : Label) : 4*t*z i-b = (4*t)*(z i-b/(4*t)) := by
    rw [mul_sub,mul_div_cancel₀ _ he]
  rw [prod_congr rfl fun i _ => hh i,prod_mul_distrib,prod_const,difference hp,
    card_univ,show Fintype.card Label = 7 from rfl]
  unfold scaled f
  generalize 4*t = e at *
  field_simp

theorem auxiliary_product :
    (∏ i, auxiliary t (4*t*z i)) = -((4*t)^14 * delta z ^ 2) := by
  have ha (i : Label) : f t t (t^6) (z i) = 0 := by
    rw [← eval_septic,← family,← hp,sevenPolynomial,pointsPolynomial,map_prod]
    exact prod_eq_zero (mem_univ i) (by rw [map_sub,aeval_X,aeval_C];simp)
  have he (i : Label) : auxiliary t (4*t*z i) =
      (4*t)^2 * (-(z i)) * (derivative (sevenPolynomial z)).eval (z i) := by
    rw [hp,family,← coe_aeval_eq_eval,eval_septic_derivative]
    have hi := ha i
    unfold f at hi
    unfold auxiliary cubic fx
    linear_combination 7*(4*t)^2 * hi
  have hz : (∏ i, z i) = -1 := by simpa [f] using difference hp 0
  simp only [he,prod_mul_distrib,prod_neg,prod_const,card_univ,
    show Fintype.card Label = 7 from rfl,Ninety.derivative_product,hz]
  ring

end Septic.HasseWitt
